"""Render the actual and linear Gaussian estimation errors for two equally likely positions."""
from datetime import datetime, timezone
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def main():
    variance = 0.5
    displacement = np.linspace(0, 6, 301)
    grid = np.linspace(-9*np.sqrt(variance), 9*np.sqrt(variance), 3001)
    density = np.exp(-grid**2/(2*variance))/np.sqrt(2*np.pi*variance)
    spacing = grid[1] - grid[0]
    # The integrand has omitted Gaussian tails below 3e-19; suffices for this illustration.
    shape = np.cosh(displacement[:,None]*grid[None,:]/(2*variance))
    mean_sech = spacing*np.sum(density[None,:]/shape, axis=1)
    error = displacement**2/4*np.exp(-displacement**2/(8*variance))*mean_sech
    linear = displacement**2*variance/(displacement**2+4*variance)
    plt.rcParams.update({"font.family":"DejaVu Sans", "font.size":9, "pdf.fonttype":42,
                         "axes.spines.right":False, "axes.spines.top":False})
    fig, ax = plt.subplots(figsize=(6.25,1.78))
    ax.plot(displacement,error,color="#176275",lw=2.2,label="Posterior mean")
    ax.plot(displacement,linear,color="#88562b",lw=1.65,ls=(0,(4,2)),label="Best linear estimate")
    ax.set(xlabel="Separation between the two positions",ylabel="Mean-square error",
           xlim=(0,6),ylim=(0,.52),yticks=[0,.2,.4])
    ax.grid(axis="y",color="#dce5e6",linewidth=.65)
    ax.tick_params(length=2.5); ax.legend(frameon=False,loc="center right",fontsize=8.5)
    fig.subplots_adjust(left=.112,right=.985,bottom=.28,top=.96)
    stamp=datetime(2026,12,2,tzinfo=timezone.utc)
    fig.savefig(Path(__file__).with_name("binary-position-uncertainty.pdf"),
                metadata={"Title":"Estimating two optical positions",
                          "CreationDate":stamp,"ModDate":stamp})
    plt.close(fig)


if __name__=="__main__":
    main()
