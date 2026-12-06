"""Recreate the per-photon bounds for a binary occupation above n background photons."""
from math import log
from pathlib import Path
from fractions import Fraction

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

from verify_two_word_optical_codes import bias_data

if __name__ == "__main__":
    noise = Fraction(99,100)
    delta = 1-float(noise)
    base = list(range(13))
    finite = [bias_data(n,noise)[1]/delta**2 for n in base]
    leading = [(2*n+1)/(2*(n+1)**2*log(2)) for n in base]
    with plt.rc_context({"font.size":10,"pdf.fonttype":42,
                         "axes.spines.top":False,"axes.spines.right":False}):
        fig,ax=plt.subplots(figsize=(6.35,2.8),layout="constrained")
        ax.plot(base,leading,color="#255764",linestyle="-",label="Critical limit")
        ax.scatter(base,finite,color="#a44824",s=18,label="Noise 0.99",zorder=3)
        ax.set(xlabel="Background photons in the transmitted mode",
               ylabel="Upper bound / δ² (ebits)",xlim=(-.25,12.25),ylim=(0,.88))
        ax.set_xticks(range(0,13,2))
        ax.grid(axis="y",color="#dce3e4",lw=.6)
        ax.legend(loc="upper right",frameon=False)
        fig.savefig(Path(__file__).with_name("binary-occupation-capacity-bound.pdf"))
