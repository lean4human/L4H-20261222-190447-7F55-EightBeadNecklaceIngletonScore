# Ingleton score of the necklace distribution on eight beads

## Original statement

Let $(a,b)$ have the $4$-necklace distribution, that is $a,b\in\{0,1,2,3\}$ with $\Pr(a,b)=\frac18$ if $b\equiv a$ or $b\equiv a+1\pmod 4$ and $\Pr(a,b)=0$ otherwise. Then the infimum of $\square(abcd)=-I(a,b)+I(a,b\mid c)+I(a,b\mid d)+I(c,d)$ over all random variables $c$ and $d$ with finitely many values that are jointly distributed with $(a,b)$ equals $\log\frac45$.

## Source or original work

Laszlo Csirmaz and Elod P. Csirmaz, arXiv 2612.04559 version 2, Section 8, opening paragraph, page 25, and Conjecture 4, Section 8.3, page 28.

## Definitions and assumptions

Entropies use natural logarithms with $0\log 0=0$, $I(a,b)=H(a)+H(b)-H(ab)$ and $I(a,b\mid c)=H(ac)+H(bc)-H(abc)-H(c)$. The variables $c$ and $d$ take values in arbitrary finite sets, and their joint law with $(a,b)$ is any law on $\{0,1,2,3\}^2\times C\times D$ whose $(a,b)$ marginal is the $4$-necklace distribution. This infimum is the Ingleton score of the pair defined in Section 2.4.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Section 8, The Ingleton score of the necklace distribution, introduction before Section 8.1

https://arxiv.org/pdf/2612.04559v2

Paper 6b2a2e67c055d8e48efa9c48 / 3 / s8intro

SHA-256: 536f79cf4a62d4d96463ae48757beb94d6ef9ef156bd05e6f74aa122e0f3ccc0

Page 25, Section 8, opening paragraph, third sentence, conjecture that this value is the Ingleton score of the necklace on eight beads, stated as Conjecture 4 on page 28

For n = 4, none of the extensive computations, taking several thousand CPU hours, gave a lower Ingleton value, and we conjecture that the value log(4/5) obtained below is the Ingleton score of the n = 4 necklace distribution (see Conjecture 4).
