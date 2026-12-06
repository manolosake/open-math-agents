"""Plot the success-weighted Bell advantage of the symmetric one-excitation decoder."""
from math import exp, lgamma, log, sqrt
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def weighted_advantage(n, fidelity):
    lam=(4*fidelity-1)/3
    a,b=(1+lam)/2,(1-lam)/2
    q=b/a
    ell=sqrt(q/(1-lam**2/a))
    if n is None:
        return (1-q)*max(0.,ell*lam*sqrt(lam)/a-q)
    total=0.
    for j in range((n-1)//2+1):
        k=n-2*j
        mass=exp(lgamma(n+1)-lgamma(j+1)-lgamma(n-j+1)+(n-j)*log(a)+j*log(b))
        mass*= (k+1)/(n-j+1)
        h0=q+2*lam*j/(n*a)
        w=lam*sqrt(k/n)/a
        total+=mass*max(0.,ell*w-(q+ell**2*h0)/2)
    return total


if __name__=="__main__":
    f=np.linspace(.5,.76,145)
    with plt.rc_context({"font.family":"DejaVu Sans","font.size":8,"pdf.fonttype":42,
                         "axes.spines.top":False,"axes.spines.right":False}):
        fig,ax=plt.subplots(figsize=(5.55,1.96),constrained_layout=True)
        for n,color,style in ((16,"#aa6948","--"),(64,"#688e9d","-."),
                              (256,"#819566",":"),(None,"#174b58","-")):
            ax.plot(f,[weighted_advantage(n,x) for x in f],color=color,linestyle=style,
                    linewidth=2 if n is None else 1.3,label="Limit" if n is None else f"n = {n}")
        ax.axvline(.625,color="#777777",ls=":",lw=.8)
        ax.set(xlim=(.5,.76),ylim=(0,None),xlabel="Bell fidelity of an individual input pair",
               ylabel="Success-weighted advantage")
        ax.set_xticks([.50,.55,.60,.625,.65,.70,.75],["0.50","0.55","0.60","5/8","0.65","0.70","0.75"])
        ax.legend(loc="upper left",frameon=False,ncol=2)
        fig.savefig(Path(__file__).with_name("symmetric-spin-decoder-figure.pdf"))
