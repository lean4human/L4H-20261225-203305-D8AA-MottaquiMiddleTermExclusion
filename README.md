# Dividing the middle term by two rules out another semiprime triple

## Original statement

A semiprime is a product of two primes, which may coincide. For a positive integer $r$, let $R(r)$ mean that $r^2$, $r^2+1$ and $r^2+2$ are all semiprimes. If $R(r)$ holds, then $p=(r^2+1)/2$ is an integer and $R(p)$ is false. In other words, at least one of $p^2,p^2+1,p^2+2$ is not a semiprime.

## Source or original work

Mottaqui Karim states and proves this exclusion in the second comment of A398403, using the sequence introduced by Zak Seidov.

## Definitions and assumptions

There is no assumption about a run at $(r^2+2)/3$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Mottaqui Karim on linked runs of three consecutive semiprimes

https://raw.githubusercontent.com/oeis/oeisdata/faa633fea89877e0ae9f325dad0f9609bc33431e/seq/A398/A398403.seq

Paper 6b2e98a8fe0c2a492dda8e1f / 5 / root

SHA-256: 13936c3298c1a31684cc542bcb2786dea0129b692af32ed2502309dcf3736081

Mottaqui Karim, OEIS A398403, revision twelve, line seven, opening assertion about the middle term of a run, with the run convention on line six.

%C A398403 For each term r, s = (r^2+2)/3 is itself a term of A179502, so both r^2, r^2+1, r^2+2 and s^2, s^2+1, s^2+2 form runs of three consecutive semiprimes.
%C A398403 For r in A179502, let p = (r^2+1)/2. Then p is never a term of A179502, i.e., p^2, p^2+1, p^2+2 are never three consecutive semiprimes. Proof: for p to be a term, q = (p^2+2)/3 would have to be prime. We show q is always the product of two integers greater than 1. Expanding p^2+2 = ((r^2+1)/2)^2 + 2 gives 4*(p^2+2) = r^4+2r^2+9 = (r^2+3)^2 - (2r)^2 = ((r+1)^2+2)*((r-1)^2+2). Since r is odd, (r+1)^2+2 and (r-1)^2+2 are each 2 times an odd number, so A = ((r+1)^2+2)/2 and B = ((r-1)^2+2)/2 are integers. Dividing both sides by 4 = 2*2 gives p^2+2 = A*B, so q = A*B/3. Since 3 does not divide r, it divides exactly one of r-1 and r+1; call the other one m. Then m^2 == 1 (mod 3), so m^2+2 == 0 (mod 3), which puts the factor 3 into exactly one of A and B. For r >= 5, A >= 19 and B >= 9, so after dividing that factor by 3, both factors of q are still greater than 1. Hence q is not prime and p is not a term of A179502.
