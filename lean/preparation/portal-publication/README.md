# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Ingleton score of the necklace distribution on eight beads

## Original statement

    Let $(a,b)$ have the $4$-necklace distribution, that is $a,b\in\{0,1,2,3\}$ with $\Pr(a,b)=\frac18$ if $b\equiv a$ or $b\equiv a+1\pmod 4$ and $\Pr(a,b)=0$ otherwise. Then the infimum of $\square(abcd)=-I(a,b)+I(a,b\mid c)+I(a,b\mid d)+I(c,d)$ over all random variables $c$ and $d$ with finitely many values that are jointly distributed with $(a,b)$ equals $\log\frac45$.

## Source or original work

    Laszlo Csirmaz and Elod P. Csirmaz, arXiv 2612.04559 version 2, Section 8, opening paragraph, page 25, and Conjecture 4, Section 8.3, page 28.

## Definitions and assumptions

    Entropies use natural logarithms with $0\log 0=0$, $I(a,b)=H(a)+H(b)-H(ab)$ and $I(a,b\mid c)=H(ac)+H(bc)-H(abc)-H(c)$. The variables $c$ and $d$ take values in arbitrary finite sets, and their joint law with $(a,b)$ is any law on $\{0,1,2,3\}^2\times C\times D$ whose $(a,b)$ marginal is the $4$-necklace distribution. This infimum is the Ingleton score of the pair defined in Section 2.4.
