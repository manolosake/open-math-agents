"""Render the analytic feedback law used in the manuscript."""
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def main():
    margin = np.linspace(0, 5, 401)
    fidelity = (2*np.exp(margin)+1)/(2*np.exp(margin)+4)
    target = np.log(13)
    with plt.rc_context({"font.family": "DejaVu Sans", "font.size": 8,
                         "axes.spines.top": False, "axes.spines.right": False,
                         "pdf.fonttype": 42}):
        fig, ax = plt.subplots(figsize=(5.3, 1.65), constrained_layout=True)
        ax.plot(margin, fidelity, color="#174b58", lw=2)
        ax.plot([0, target, target], [0.9, 0.9, 0.5], color="#718081", ls="--", lw=0.9)
        ax.scatter([target], [0.9], s=20, color="#174b58", zorder=3)
        ax.annotate(r"90% at $a=\ln 13$", (target, 0.9), xytext=(8,-13),
                    textcoords="offset points", color="#174b58")
        ax.set(xlim=(0,5), ylim=(0.5,1.01), xlabel="Rescaled budget $a$", ylabel="Bell fidelity",
               xticks=range(6), yticks=[0.5,0.7,0.9,1.0])
        ax.tick_params(length=3)
        fig.savefig(Path(__file__).with_name("feedback-fidelity-curve.pdf"),
                    metadata={"Title":"Feedback and conditional Bell fidelity",
                              "Author":"Manuel Alejandro Ponce Martínez",
                              "CreationDate":None, "ModDate":None})
        plt.close(fig)


if __name__ == "__main__":
    main()
