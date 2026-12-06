"""Plot the exact Bell-pair fidelity and success probability for one isotropic state."""
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FixedFormatter, FixedLocator
import numpy as np


def main():
    with plt.rc_context({"font.size": 9, "font.family": "DejaVu Sans",
                         "axes.spines.top": False, "axes.spines.right": False,
                         "pdf.fonttype": 42}):
        fig, ax = plt.subplots(figsize=(6.2, 2.7), layout="constrained")
        for dim, color in [(16, "#9a4c25"), (64, "#186372"), (256, "#404767")]:
            overlap = 5.0
            alpha = (dim*overlap - 1)/(dim - overlap)
            weight = (overlap - 1)/(dim - 1)
            ceiling = (1 + 2*alpha)/(2*(2+alpha))
            target = np.linspace(0.50001, ceiling, 550)
            success = np.minimum(1.0, weight/(2*target - 1))
            ax.plot(target, success, lw=2, color=color, label=f"{dim} input levels")
            ax.plot(ceiling, success[-1], "o", ms=4, color=color)
        ax.set(xlabel="Required Bell fidelity", ylabel="Maximum success probability",
               xlim=(0.50, 0.85), ylim=(0.021, 1.16), yscale="log")
        ticks = [0.03, 0.1, 0.3, 1.0]
        ax.yaxis.set_major_locator(FixedLocator(ticks))
        ax.yaxis.set_major_formatter(FixedFormatter(["0.03", "0.10", "0.30", "1.00"]))
        ax.grid(axis="y", which="major", color="#d9dddd", linewidth=0.7)
        ax.legend(loc="lower center", bbox_to_anchor=(0.5, 1.01), ncol=3,
                  columnspacing=1.3, frameon=False, fontsize=8)
        fig.savefig(Path(__file__).with_name("isotropic-decoding-probability.pdf"),
                    metadata={"Title": "Maximum probability of a heralded Bell pair"})
        plt.close(fig)


if __name__ == "__main__":
    main()
