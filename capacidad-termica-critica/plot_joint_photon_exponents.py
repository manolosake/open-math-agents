"""Plot the analytically derived success exponents at the qubit fidelity frontier."""
from math import log
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from verify_joint_photon_decoding import costs

width = np.linspace(1.10, 5.0, 350)
photons = width/(2*(width-1))
direct, feedback = zip(*(costs(B,c) for B,c in zip(width,photons)))
with plt.rc_context({"font.size": 9.5, "axes.spines.top": False,
                     "axes.spines.right": False, "pdf.fonttype": 42}):
    fig, ax = plt.subplots(figsize=(6.5, 2.75), layout="constrained")
    ax.plot(width,direct,color="#234d60",lw=2,label="Equal photon counts")
    ax.plot(width,feedback,color="#9a461e",lw=2,ls="--",label="Use Bob's reported subspace")
    ax.axvline(1.5,color="#a3a7a8",ls=":",lw=1)
    ax.set(xlim=(1.1,5),xlabel=r"Mode budget $B/\ln r_f$",
           ylabel=r"Success exponent $E/\ln r_f$")
    ax.legend(frameon=False,loc="upper left")
    ax.grid(axis="y",color="#dbdede",lw=.5)
    fig.savefig(Path(__file__).with_name("joint-photon-success-exponents.pdf"))
