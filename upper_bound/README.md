# Independent upper-bound experiment: affine extraction

This is an exact CNF solver, not a new claim about P versus NP. It recognizes
a complete set of forbidden assignments of one parity on a fixed support
and replaces that set of clauses by the opposite parity equation.
Gaussian elimination represents the resulting affine subspace implicitly.
Remaining clauses are simplified by affine implications; if necessary,
branch on one undetermined literal. Both branches are exhaustive.

Correctness: each clause forbids precisely one assignment on its support.
A full parity half-cube therefore has exactly the complement parity as its
solution set. Row operations preserve the solution set. Removing an implied
true clause or an implied false literal preserves satisfiability relative to
the affine system. Branching constrains a previously undetermined variable,
reducing affine dimension by one in each child. Induct on that dimension:
an inconsistent row or empty residual clause is unsatisfiable; when no
residual clauses remain, triangular back substitution constructs a witness.
Every branch is exhaustive and sound, hence failure of both proves UNSAT.

For explicit CNF input of length L and n explicitly indexed variables,
the work per node is polynomial in L+n, including integer bit operations.
Each branch lowers affine dimension, so at most 2^(n-r+1)-1 nodes are
visited when root extraction produces rank r. Pure affine CNFs therefore
take polynomial time. This is an elementary hybrid algorithm, not a novel
general SAT upper bound. General CNFs can have r=0; the exponential
worst-case guarantee has not been improved. Sparse indices can inflate n;
no polynomial-in-log(n) claim is made. Python recursion limits also bound
the runnable prototype on large non-affine inputs.

Run: python -m unittest discover -s upper_bound -v
Random oracle comparison: 1,400 formulas (1–7 variables), fixed seed.
Parity chains up to 64 variables resolve at one node. Contradictory parity
also resolves at one node. These are bounded executable tests, not Lean
formalization or an asymptotic proof derived from tests.

Scope: independent of Phase XXXV changes; no manuscript inventory changes,
no closure of I-2, I-16 or I-32. Next research question: whether non-affine
constraints admit a polynomial-size elimination representation, including
all intermediate bit costs. Gaussian elimination alone does not show this.
