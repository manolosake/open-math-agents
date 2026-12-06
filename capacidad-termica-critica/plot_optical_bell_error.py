"""Plot the single-use Bell-error bounds along delta = 1/L^2."""
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np

from verify_optical_bell_error import one_mode_upper, packet_lower


def main():
    levels = np.geomspace(6, 1500, 58)
    attained, upper = [], []
    for level in levels:
        delta = 1/level**2
        attained.append(packet_lower(1-delta, level)[0] / (delta*level))
        upper.append(one_mode_upper(1-delta, level) / (delta*level))
    plt.rcParams.update({"font.size": 9, "pdf.fonttype": 42})
    fig, ax = plt.subplots(figsize=(6.3, 2.65), layout="constrained")
    ax.fill_between(levels, attained, upper, color="#e5eeec")
    ax.plot(levels, upper, color="#387386", label="Upper bound for every protocol", lw=1.85)
    ax.plot(levels, attained, color="#9e492b", label="Two position packets", lw=1.85)
    ax.axhline(4, lw=.9, ls="--", color="#515b59")
    ax.set_xscale("log")
    ax.set_xlim(levels[0], levels[-1])
    ax.set_xticks([10, 30, 100, 300, 1000], labels=["10","30","100","300","1,000"])
    ax.set_xlabel(r"Log inverse Bell-error probability, $L=\ln(1/E)$")
    ax.set_ylabel(r"Bell advantage $W/(\delta E L)$")
    ax.spines[["top","right"]].set_visible(False)
    ax.grid(axis="y", color="#dbdedd", linewidth=.65)
    ax.legend(loc="upper right", frameon=False, fontsize=8)
    fig.savefig(Path(__file__).with_name("single-use-bell-error.pdf"), bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    main()
