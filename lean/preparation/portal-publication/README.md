# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kurzyński’s question on state-independent contextuality for identical particles in arbitrary dimension

## Original statement

    For every single-particle dimension $d\ge 3$ and every boson number $N>1$, does there exist a finite mode measurement scenario that exhibits state-independent contextuality? For fermions, does such a scenario exist for every $d\ge 4$ and every $1<N<d-1$? The scenario may depend on the particle statistics, $d$, and $N$. In each case the same scenario and the same witness must work for every state in the sector with exactly $N$ particles.

## Source or original work

    Paweł Kurzyński, Contextuality of Identical Particles. The question appears on page five of the first preprint, as the first question under Major open problems.

## Definitions and assumptions

    The particles are identical and noninteracting. A mode is a one-dimensional subspace of the single-particle space $\mathbb C^d$. Choose a finite collection of distinct modes and a finite family $\mathcal C$ of distinct measurement contexts. Each context $C$ consists of $d$ modes forming an orthonormal basis when represented by unit vectors. Each mode belongs to at least two distinct contexts. The dimension $d$ is the dimension of the single-particle space.
    
    A deterministic noncontextual assignment $v$ assigns one occupation number to each mode, shared across all contexts containing that mode. Bosonic values lie in $\mathbb N_0$ and fermionic values lie in $\{0,1\}$. The conservation condition is $\sum_{m\in C}v(m)=N$ in every context $C$.
    
    Let $p_\rho(a\mid C)$ be the Born probability of the occupation tuple $a$ when measuring $C$ in the state $\rho$. The state space is the symmetric $N$-particle sector for bosons and the antisymmetric $N$-particle sector for fermions. State independence means that a single real linear inequality, specified by real coefficients $w_C(a)$ and bound $b$, satisfies both conditions below.
    
    $$
    \sum_{C\in\mathcal C}w_C(v|_C)\le b\quad\text{for every admissible assignment }v,
    $$
    
    $$
    \sum_{C\in\mathcal C}\sum_a w_C(a)\,p_\rho(a\mid C)>b\quad\text{for every quantum state }\rho.
    $$
    
    Here $a$ ranges over the possible occupation tuples in $C$. The first condition also holds for any probability mixture of admissible assignments. A Kochen–Specker contradiction, in which there are no such assignments, is included by taking all coefficients equal to one and the bound equal to zero. A linear inequality holds for all quantum states strictly on the indicated side if it holds strictly there for every pure state.
