"""Run high-dimensional bump comparisons and the fixed-accuracy size sweep."""
import hashlib
import json
import os
import platform
import subprocess
import sys
from datetime import datetime, timezone
from importlib.metadata import version
from pathlib import Path


def hardware_info():
    if platform.system() != "Darwin":
        return {"processor": platform.processor()}
    data = json.loads(subprocess.check_output(
        ["/usr/sbin/system_profiler", "SPHardwareDataType", "-json"], text=True))
    hardware = data["SPHardwareDataType"][0]
    # Record benchmark-relevant fields only (no serial numbers or UUIDs).
    return {key: hardware[key] for key in
            ("machine_model", "chip_type", "number_processors", "physical_memory") if key in hardware}


def main():
    root = Path(__file__).resolve().parent
    env = os.environ.copy()
    for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
        env[name] = "1"
    env.setdefault("MPLCONFIGDIR", "/tmp/relu-quadrature-matplotlib")
    metadata = dict(started_utc=datetime.now(timezone.utc).isoformat(),
                    platform=platform.platform(), machine=platform.machine(),
                    hardware=hardware_info(), python=platform.python_version(),
                    packages={name: version(name) for name in ("pyganak", "numpy", "matplotlib")},
                    rounding="floor", commands=[["compare_special.py", "bumps"]],
                    threads={k: env[k] for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "VECLIB_MAXIMUM_THREADS")},
                    source_sha256={name: hashlib.sha256((root / name).read_bytes()).hexdigest()
                                   for name in ("relu_quadrature.py", "compare_special.py", "network_utils.py")})
    path = root / "bumps_environment.json"
    path.write_text(json.dumps(metadata, indent=2) + "\n")
    subprocess.run([sys.executable, "compare_special.py", "bumps"], cwd=root, env=env, check=True)
    metadata["completed_utc"] = datetime.now(timezone.utc).isoformat()
    metadata["data_sha256"] = {"bumps_timings.csv": hashlib.sha256((root / "bumps_timings.csv").read_bytes()).hexdigest()}
    path.write_text(json.dumps(metadata, indent=2) + "\n")
    subprocess.run([sys.executable, "benchmark_size.py"], cwd=root, env=env, check=True)
    subprocess.run([sys.executable, "plot_comparison.py"], cwd=root, env=env, check=True)



if __name__ == "__main__":
    main()
