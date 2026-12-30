# An exact rotating absorption pattern on a connected graph

December 5, 2026. Solo hand construction and instability test for the [original Mirollo–Strogatz almost-everywhere conjecture and 2,327-citation receipt](20261205-ten-distinct-papers-mirollo-strogatz-admission.md). Unscored. The graph has an exact nonsynchronous orbit that continually changes its firing groups; the orbit is unstable. Its existence rules out using “groups only coalesce” to prove the graph conjecture.

## The graph and dynamics

Each of four blocks \(B_j=\{L_j,L'_j,R_j\}\), \(j\in\mathbb Z/4\mathbb Z\), is a triangle. Join \(R_j\) to every vertex of \(B_{j+1}\) with undirected edges; add no other edges. Use identical dynamics \(\dot x=I-x\), \(I=379/369>1\), threshold 1, reset 0, and a pulse \(\epsilon=3/10\) on every edge. The uncoupled rising curve \(x=I(1-e^{-t})\) is strictly concave and increasing through threshold. At an event the firing set is completed by positive pulses from all recruited vertices until no new vertex fires, then all firing vertices are reset to zero; inputs to a vertex already firing during this event do not survive reset. This is the ordinary saturated-pulse absorption convention, with no additional refractory period.

Set \(s=4/5\), \(\Delta=\log(5/4)\). At time \(t_j=j\Delta\), the firing set is \(B_j\cup\{R_{j-1}\}\), indices interpreted modulo four. It always has four members and never the entire population. A new block fires with one member of the preceding block, while the other two vertices of that preceding block stay below threshold.

## Check all thresholds

Starting from its last reset at \(t_{j-4}\), \(L_j\) receives one pulse at \(t_{j-3}\) (from \(R_j\) firing again) and one at \(t_{j-1}\) (from \(R_{j-1}\)). Its twin has the same history. Thus both reach threshold at \(t_j\) because
\[
I(1-s^4)+\epsilon(s^3+s)=1.
\]
The vertex \(R_j\) was last reset at \(t_{j-3}\). It receives the repeat pulse from \(R_{j+1}\) at \(t_{j-2}\), then the first pulse from \(R_{j-1}\) at \(t_{j-1}\). Its potential immediately before \(t_j\) is \(I(1-s^3)+\epsilon(s^2+s)\). Its deficit is
\[
(1-s)s^2(Is-\epsilon),
\]
strictly between 0 and \(\epsilon\), since \(\epsilon<Is<1\). The pulse from either \(L_j\) therefore suffices to recruit it.

The vertex \(R_{j-1}\) had its own block event at \(t_{j-1}\) and has had no intervening inputs. Its potential \(I(1-s)\) lies strictly between \(1-3\epsilon\) and \(1-2\epsilon\). It fires after the three inputs from the new block. Each of \(L_{j-1},L'_{j-1},R_{j-2}\), likewise reset at \(t_{j-1}\), receives only its one input and remains below threshold. The only other vertices outside the announced set receiving any pulse now are the three members of \(B_{j+1}\), receiving one each from \(R_j\). That is one of the already accounted-for earlier pulses for their own next event. Their voltage after it is strictly below their next pre-event voltage (it drifts monotonically for a positive time). The same monotone increase between resets and the verified pre-event voltages show that no vertex fires early between any two scheduled events. This checks the positive pulse counts, eligibility, and absence of an unintended cascade for the entire repeating orbit.

## The actual timing perturbation expands

The strict inequalities give the same cascade for nearby prescribed histories. The twins can be treated as one initiating time: after one block event they are both reset, have identical inputs from every other vertex, and one pulse also suffices if a small initial difference makes one lead at the very first event. For an admissible history with these same firing sets, write \(q_j=\exp(t_j)\). For the initiating twin the free-decay formula gives
\[
q_j=\alpha q_{j-4}-\beta q_{j-3}-\beta q_{j-1},
\qquad \alpha=I/(I-1)>0,\quad\beta=\epsilon/(I-1)>0.
\]
The polynomial \(p(z)=z^4+\beta z^3+\beta z-\alpha\) has the positive root \(r=1/s\). At \(-r\), \(p(-r)=-2\beta(r^3+r)<0\), while it tends to \(+\infty\) along the negative real axis. There is a real root \(z_-<-r\). Consequently \(q_j=r^j+\eta z_-^j\) gives nearby firing histories initially and a growing relative perturbation. This is an admissible state perturbation: set the state just after a block event by assigning the previous four exponential times and using each nonfiring vertex's most recent reset and its later known inputs. All assigned states are in \([0,1)\) near the exact history; starting there reproduces the future recurrence while the strict event inequalities hold. The deviation changes physical gaps \(\log(q_{j+1}/q_j)\), not just the time origin. A gap also determines the next initiating twin's state immediately after the current event because the next firing is spontaneous and has no intervening inputs. Choosing tiny amplitudes along this mode produces a fixed small departure in the return section after arbitrarily many circuits. Thus this wave is unstable; arbitrarily long survival on open sets of starts does not imply survival forever on a positive-measure set.

More generally, any uniform rotating leaky wave with each event's first firing vertex last reset \(d\ge2\) events earlier and a fixed intervening pulse pattern gives \(q_j=\alpha q_{j-d}-\sum_{\ell=1}^{d-1}\beta_\ell q_{j-\ell}\), \(\beta_\ell\ge0\). If its timing mode has positive root \(r\), no characteristic root has modulus less than \(r\), by applying the triangle inequality to \(z^d+\sum_\ell\beta_\ell z^{d-\ell}=\alpha\). If a kick occurs one event before the leader and the positive powers in this polynomial have greatest common divisor one, equality forces \(z=r\). This is a characteristic-root obstruction; for a different graph one must still show which modes are attainable in its return section. A stable fixed-history wave with this mechanism should not be sought by merely increasing the ring length.

**Next test and limits.** A counterexample still needs a positive-measure basin in the actual reset dynamics. Try event orders where leader-reset ages or pulse histories change across a period, or where a different preceding cascade destroys access to the expanding timing modes; do not count the orbit exhibited here. Close literature matches are the local synchronization analysis of [Vilar–Corral](https://arxiv.org/pdf/cond-mat/9807403#page=1) and the phase-update ring models of [Díaz-Guilera et al.](https://arxiv.org/pdf/cond-mat/9712200), which use other coupling specifications or conclusions. No independent verification or priority claim.
