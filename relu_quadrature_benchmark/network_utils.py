"""Shared rational network representation and NumPy evaluation."""
from dataclasses import dataclass
import numpy as np

BATCH = 32768


@dataclass
class Network:
    weights: list
    biases: list

    def arrays(self):
        return [(np.asarray(w, dtype=float).T, np.asarray(b, dtype=float))
                for w, b in zip(self.weights, self.biases, strict=True)]


def evaluate(x, layers):
    for w, b in layers[:-1]:
        x = x @ w + b
        np.maximum(x, 0, out=x)
    w, b = layers[-1]
    return (x @ w + b).ravel()
