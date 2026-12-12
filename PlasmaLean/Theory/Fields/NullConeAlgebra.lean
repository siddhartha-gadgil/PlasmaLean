/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# The leading-multipole identity on the null cone: the algebra

Part of Q-40 (N-219), note §11. Let `H` be harmonic and homogeneous of degree `L`, `m = 2L + 1`,
`S = x · x`, and work with the atoms

  `G = ∇H · ∇H`, `K = ∇H · ∇G`, `M = ∇H · ∇K`

(so `K` and `M` are twice the note's `∇H · ∇²H · ∇H` and `∇H · ∇K`). For `Φ₀ = H S^(−m/2)` and
`B = ∇Φ₀ = S^(−(m+2)/2) V`, `V = S ∇H − m H x`, the functions `q, p, w` of the rank form are
`S^(−(m+1)) Q1`, `S^(−(6L+7)/2) P1` and `½ S^(−(4L+5)) W1` with the polynomials `Q1, P1, W1`
below, and their gradients are powers of `S` times `a = S ∇Q1 − (4L+4) Q1 x`,
`b = S ∇P1 − (6L+7) P1 x`, `c = S ∇W1 − (8L+10) W1 x`.

This file is pure commutative algebra over an arbitrary commutative ring, with the gradients of
`Q1, P1, W1` written in the frame `v = (x, ∇H, ∇G, ∇K, ∇M)` (`dQ1, dP1, dW1`).

* `cross_u_w`: **the identity behind (13).** With `u = 2(L+2) Q1 b − (3L+7) P1 a` and
  `w = W1 P1 a − 2 Q1 W1 b + P1 Q1 c`,

    `u × w = S² (c₀ H¹¹ (x × Θ) + S R)`,  `Θ = L H ∇G − 2(L−1) G ∇H`,

  with `c₀ = −32 (2L+1)⁴ (3L+2)² (4L+1)` and an explicit remainder `R`. It needs no relations
  between the atoms: it is a ring identity, checked coefficient by coefficient in the frame `v`
  (`pair01` … `pair34`, remainders generated and verified in sympy).
* `smul_cross_u_w`: with the Euler relations `x · a = −2(L+2) S Q1`, `x · b = −(3L+7) S P1`,
  `x · c = −(4L+10) S W1`, `S (u × w) = −P1 Q1 det(a, b, c) x`. So `R(B) = 0` forces
  `u × w = 0`.
* `dot_V_*`: the dot-product relations `V · V = S Q1`, `V · a = S P1`, `2 V · b = S W1`, and the
  Euler relations for `a, b, c`, from the relations among the atoms.
-/

@[expose] public section

namespace PlasmaLean.Fields.NullCone

open Matrix

-- The generated atoms share the signature `(L H G K M S)`, and the generated identities one simp
-- set; not every atom uses every variable, nor every identity every simp lemma.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {R : Type*} [CommRing R]

/-- `Q1 = m H² + S G`. -/
def Q1 (L H G S : R) : R := (2 * L + 1) * H ^ 2 + S * G

/-- `P1 = 2m(3L+2) H³ + 2(6L+3) S H G + S² K`. -/
def P1 (L H G K S : R) : R :=
  2 * (2 * L + 1) * (3 * L + 2) * H ^ 3 + 2 * (6 * L + 3) * S * H * G + S ^ 2 * K

/-- `W1`, defined by `2 V · b = S W1`. -/
def W1 (L H G K M S : R) : R :=
  56 * H^4 + 2 * M * S^3 + 12 * G^2 * S^2 + 240 * H^4 * L^3 + 276 * L * H^4 + 448 * H^4 * L^2 +
    24 * L * G^2 * S^2 + 26 * H * K * S^2 + 108 * G * S * H^2 + 52 * H * K * L * S^2 +
    360 * G * S * H^2 * L^2 + 396 * G * L * S * H^2

/-- Gradient coefficients of `Q1` in the frame `(x, ∇H, ∇G, ∇K, ∇M)`. -/
def dQ1 (L H G K M S : R) : Fin 5 → R :=
  ![2 * G,
    2 * H + 4 * H * L,
    S,
    0,
    0]

/-- Gradient coefficients of `P1` in the frame `(x, ∇H, ∇G, ∇K, ∇M)`. -/
def dP1 (L H G K M S : R) : Fin 5 → R :=
  ![4 * K * S + 12 * G * H + 24 * G * H * L,
    12 * H^2 + 6 * G * S + 36 * H^2 * L^2 + 42 * L * H^2 + 12 * G * L * S,
    6 * H * S + 12 * H * L * S,
    S^2,
    0]

/-- Gradient coefficients of `W1` in the frame `(x, ∇H, ∇G, ∇K, ∇M)`. -/
def dW1 (L H G K M S : R) : Fin 5 → R :=
  ![12 * M * S^2 + 48 * S * G^2 + 216 * G * H^2 + 96 * L * S * G^2 + 104 * H * K * S
      + 720 * G * H^2 * L^2 + 792 * G * L * H^2 + 208 * H * K * L * S,
    224 * H^3 + 26 * K * S^2 + 960 * H^3 * L^3 + 1104 * L * H^3 + 1792 * H^3 * L^2
        + 52 * K * L * S^2 + 216 * G * H * S + 720 * G * H * S * L^2 + 792 * G * H * L * S,
    24 * G * S^2 + 108 * S * H^2 + 48 * G * L * S^2 + 360 * S * H^2 * L^2 + 396 * L * S * H^2,
    26 * H * S^2 + 52 * H * L * S^2,
    2 * S^3]

/-- Part 0 of `r01`. -/
def r01_0 (L H G K M S : R) : R :=
  -1024 * G^2 * H^9 - 256 * K * H^10 - 400896 * G^2 * H^9 * L^4 - 276416 * G^2 * H^9 * L^3
      - 150784 * G^2 * H^9 * L^5 - 93632 * G^2 * H^9 * L^2 - 76032 * K * H^10 * L^7
      - 41472 * K * H^10 * L^8 - 15744 * L * G^2 * H^9 - 1088 * K * L * H^10 - 896 * H^7 * K^2 * S^2
      - 208 * H^4 * K^3 * S^4

/-- Part 1 of `r01`. -/
def r01_1 (L H G K M S : R) : R :=
  52 * G^2 * K^3 * S^6 + 288 * K * G^5 * S^5 + 384 * M * S * H^9 + 960 * S * G^3 * H^7
      + 1728 * H * G^6 * S^4 + 4992 * K * H^10 * L^2 + 6336 * G^4 * H^5 * S^2
      + 6336 * G^5 * H^3 * S^3 + 6912 * K * H^10 * L^6 + 42928 * K * H^10 * L^3
      + 110432 * K * H^10 * L^4 + 115584 * K * H^10 * L^5

/-- Part 2 of `r01`. -/
def r01_2 (L H G K M S : R) : R :=
  165888 * G^2 * H^9 * L^8 + 330240 * G^2 * H^9 * L^6 + 442368 * G^2 * H^9 * L^7
      - 223872 * S * G^3 * H^7 * L^4 - 163584 * G^4 * H^5 * L^5 * S^2 - 154176 * S * G^3 * H^7 * L^3
      - 92160 * G^5 * H^3 * L^4 * S^3 - 82944 * G^5 * H^3 * L^5 * S^3
      - 69120 * G^4 * H^5 * L^6 * S^2 - 63360 * G^4 * H^5 * L^4 * S^2 - 34752 * S * G^3 * H^7 * L^2
      - 28864 * H^7 * K^2 * L^3 * S^2

/-- Part 3 of `r01`. -/
def r01_3 (L H G K M S : R) : R :=
  -22416 * H^7 * K^2 * L^2 * S^2 - 16896 * M * S * H^9 * L^6 - 13824 * H * G^6 * L^4 * S^4
      - 9216 * M * S * H^9 * L^7 - 8448 * S * G^3 * H^7 * L^5 - 7936 * K * G^2 * H^6 * S^2
      - 7328 * L * H^7 * K^2 * S^2 - 6912 * H * G^6 * L^3 * S^4 - 6400 * H^7 * K^2 * L^4 * S^2
      - 5232 * K * G^3 * H^4 * S^3 - 3392 * G * K * S * H^8 - 2608 * G * H^5 * K^2 * S^3

/-- Part 4 of `r01`. -/
def r01_4 (L H G K M S : R) : R :=
  -1568 * G^2 * H^3 * K^2 * S^4 - 1560 * H^4 * K^3 * L^2 * S^4 - 1152 * K * G^5 * L^3 * S^5
      - 1092 * L * H^4 * K^3 * S^4 - 288 * H * M * G^4 * S^5 - 156 * G * H^2 * K^3 * S^5
      - 144 * K * G^4 * H^2 * S^4 - 48 * K * M * G^3 * S^6 + 8 * M * H^3 * K^2 * S^5
      + 128 * K * M * H^6 * S^3 + 144 * H * G^3 * K^2 * S^5 + 208 * L * G^2 * K^3 * S^6

/-- Part 5 of `r01`. -/
def r01_5 (L H G K M S : R) : R :=
  208 * G^2 * K^3 * L^2 * S^6 + 208 * H^4 * K^3 * L^3 * S^4 + 384 * M * G^3 * H^3 * S^4
      + 864 * K * L * G^5 * S^5 + 960 * L * S * G^3 * H^7 + 1248 * H^4 * K^3 * L^4 * S^4
      + 1536 * G * M * H^7 * S^2 + 1824 * M * G^2 * H^5 * S^3 + 3584 * M * S * H^9 * L^5
      + 3968 * L * M * S * H^9 + 8640 * H * L * G^6 * S^4 + 10368 * H * G^6 * L^2 * S^4

/-- Part 6 of `r01`. -/
def r01_6 (L H G K M S : R) : R :=
  11520 * H^7 * K^2 * L^6 * S^2 + 16480 * M * S * H^9 * L^2 + 17664 * H^7 * K^2 * L^5 * S^2
      + 32512 * M * S * H^9 * L^4 + 33984 * M * S * H^9 * L^3 + 36864 * G^5 * H^3 * L^3 * S^3
      + 42048 * L * G^5 * H^3 * S^3 + 47808 * L * G^4 * H^5 * S^2 + 89856 * G^5 * H^3 * L^2 * S^3
      + 114624 * G^4 * H^5 * L^3 * S^2 + 127296 * G^4 * H^5 * L^2 * S^2
      + 165888 * S * G^3 * H^7 * L^7

/-- Part 7 of `r01`. -/
def r01_7 (L H G K M S : R) : R :=
  253440 * S * G^3 * H^7 * L^6 - 231104 * K * G^2 * H^6 * L^3 * S^2
      - 196080 * K * G^2 * H^6 * L^2 * S^2 - 122608 * G * K * S * H^8 * L^3
      - 95056 * G * K * S * H^8 * L^2 - 88416 * K * G^3 * H^4 * L^2 * S^3
      - 65072 * K * L * G^2 * H^6 * S^2 - 63744 * K * G^3 * H^4 * L^3 * S^3
      - 36912 * K * L * G^3 * H^4 * S^3 - 35728 * G * H^5 * K^2 * L^2 * S^3
      - 29440 * G * K * L * S * H^8 - 18432 * G * M * H^7 * L^6 * S^2

/-- Part 8 of `r01`. -/
def r01_8 (L H G K M S : R) : R :=
  -17040 * G * L * H^5 * K^2 * S^3 - 16128 * M * G^2 * H^5 * L^5 * S^3
      - 15360 * G * M * H^7 * L^5 * S^2 - 13344 * G * H^5 * K^2 * L^3 * S^3
      - 10752 * M * G^3 * H^3 * L^3 * S^4 - 9216 * M * G^3 * H^3 * L^4 * S^4
      - 8832 * M * G^2 * H^5 * L^4 * S^3 - 8064 * K * G^4 * H^2 * L^3 * S^4
      - 6544 * L * G^2 * H^3 * K^2 * S^4 - 6048 * K * G^4 * H^2 * L^2 * S^4
      - 3456 * H * M * G^4 * L^2 * S^5 - 3456 * K * G^4 * H^2 * L^4 * S^4

/-- Part 9 of `r01`. -/
def r01_9 (L H G K M S : R) : R :=
  -2464 * G^2 * H^3 * K^2 * L^2 * S^4 - 2304 * H * M * G^4 * L^3 * S^5
      - 2304 * M * G^3 * H^3 * L^2 * S^4 - 1728 * H * L * M * G^4 * S^5
      - 1728 * K * L * G^4 * H^2 * S^4 - 364 * G * L * H^2 * K^3 * S^5 - 192 * K * L * M * G^3 * S^6
      - 192 * K * M * G^3 * L^2 * S^6 + 8 * G * H * M * K^2 * S^6 + 48 * L * M * H^3 * K^2 * S^5
      + 64 * M * H^3 * K^2 * L^3 * S^5 + 96 * M * H^3 * K^2 * L^2 * S^5

/-- Part 10 of `r01`. -/
def r01_10 (L H G K M S : R) : R :=
  144 * K * M * G^2 * H^2 * S^5 + 320 * G * K * M * H^4 * S^4 + 416 * G * H^2 * K^3 * L^2 * S^5
      + 960 * K * L * M * H^6 * S^3 + 1040 * G * H^2 * K^3 * L^3 * S^5
      + 1152 * L * M * G^3 * H^3 * S^4 + 1248 * H * L * G^3 * K^2 * S^5
      + 1536 * K * M * H^6 * L^4 * S^3 + 2688 * H * G^3 * K^2 * L^3 * S^5
      + 2688 * K * M * H^6 * L^2 * S^3 + 3264 * H * G^3 * K^2 * L^2 * S^5
      + 3328 * K * M * H^6 * L^3 * S^3

/-- Part 11 of `r01`. -/
def r01_11 (L H G K M S : R) : R :=
  9472 * G * K * S * H^8 * L^4 + 12864 * L * M * G^2 * H^5 * S^3 + 13568 * G * L * M * H^7 * S^2
      + 18496 * G^2 * H^3 * K^2 * L^3 * S^4 + 18560 * K * G^2 * H^6 * L^4 * S^2
      + 19584 * G^2 * H^3 * K^2 * L^4 * S^4 + 25536 * M * G^2 * H^5 * L^3 * S^3
      + 31392 * M * G^2 * H^5 * L^2 * S^3 + 34176 * G * H^5 * K^2 * L^5 * S^3
      + 38720 * G * H^5 * K^2 * L^4 * S^3 + 39168 * G * K * S * H^8 * L^7
      + 39424 * G * M * H^7 * L^4 * S^2

/-- Part 12 of `r01`. -/
def r01_12 (L H G K M S : R) : R :=
  43392 * K * G^3 * H^4 * L^4 * S^3 + 46080 * G * M * H^7 * L^2 * S^2
      + 57600 * K * G^3 * H^4 * L^5 * S^3 + 71424 * G * M * H^7 * L^3 * S^2
      + 149760 * K * G^2 * H^6 * L^6 * S^2 + 158976 * G * K * S * H^8 * L^6
      + 181120 * G * K * S * H^8 * L^5 + 254976 * K * G^2 * H^6 * L^5 * S^2
      - 192 * K * M * G^2 * H^2 * L^3 * S^5 + 32 * G * H * L * M * K^2 * S^6
      + 32 * G * H * M * K^2 * L^2 * S^6 + 384 * G * K * M * H^4 * L^4 * S^4

/-- Part 13 of `r01`. -/
def r01_13 (L H G K M S : R) : R :=
  384 * K * M * G^2 * H^2 * L^2 * S^5 + 528 * K * L * M * G^2 * H^2 * S^5
      + 1904 * G * K * L * M * H^4 * S^4 + 2880 * G * K * M * H^4 * L^3 * S^4
      + 3872 * G * K * M * H^4 * L^2 * S^4

/-- Remainder coefficient of `x × h`. -/
def r01 (L H G K M S : R) : R :=
  r01_0 L H G K M S + r01_1 L H G K M S + r01_2 L H G K M S + r01_3 L H G K M S + r01_4 L H G K M S
      + r01_5 L H G K M S + r01_6 L H G K M S + r01_7 L H G K M S + r01_8 L H G K M S
      + r01_9 L H G K M S + r01_10 L H G K M S + r01_11 L H G K M S + r01_12 L H G K M S
      + r01_13 L H G K M S

/-- Part 0 of `r02`. -/
def r02_0 (L H G K M S : R) : R :=
  -469248 * G * H^10 * L^6 - 393856 * G * H^10 * L^5 - 304128 * G * H^10 * L^7
      - 193408 * G * H^10 * L^4 - 82944 * G * H^10 * L^8 - 55200 * G * H^10 * L^3
      - 8384 * G * H^10 * L^2 - 1344 * H^6 * K^2 * S^3 - 512 * G * L * H^10 - 384 * K * S * H^9
      - 312 * H^3 * K^3 * S^5 - 96 * G^3 * K^2 * S^6

/-- Part 1 of `r02`. -/
def r02_1 (L H G K M S : R) : R :=
  192 * M * H^8 * S^2 - 216704 * K * S * H^9 * L^5 - 209664 * S * G^2 * H^8 * L^6
      - 205440 * S * G^2 * H^8 * L^5 - 175104 * K * S * H^9 * L^6 - 143616 * K * S * H^9 * L^4
      - 93504 * S * G^2 * H^8 * L^4 - 82944 * S * G^2 * H^8 * L^7 - 58320 * K * S * H^9 * L^3
      - 57600 * K * S * H^9 * L^7 - 42624 * H^6 * K^2 * L^3 * S^3 - 29712 * H^6 * K^2 * L^2 * S^3

/-- Part 2 of `r02`. -/
def r02_2 (L H G K M S : R) : R :=
  -29248 * H^6 * K^2 * L^4 * S^3 - 20608 * M * H^8 * L^4 * S^2 - 19968 * M * H^8 * L^5 * S^2
      - 16576 * K * S * H^9 * L^2 - 16416 * S * G^2 * H^8 * L^3 - 10088 * L * H^6 * K^2 * S^3
      - 8064 * M * H^8 * L^3 * S^2 - 7296 * H^6 * K^2 * L^5 * S^3 - 6912 * M * H^8 * L^6 * S^2
      - 4320 * K * G^2 * H^5 * S^3 - 3552 * G * H^4 * K^2 * S^4 - 3456 * K * L * S * H^9

/-- Part 3 of `r02`. -/
def r02_3 (L H G K M S : R) : R :=
  -2976 * K * G^3 * H^3 * S^4 - 2304 * G * K * H^7 * S^2 - 2304 * G^2 * H^2 * K^2 * S^5
      - 1456 * H^3 * K^3 * L^2 * S^5 - 1300 * L * H^3 * K^3 * S^5 - 576 * H * K * G^4 * S^5
      - 312 * G * H * K^3 * S^6 - 208 * H^3 * K^3 * L^3 * S^5 - 120 * L * G^3 * K^2 * S^6
      + 4 * G * M * K^2 * S^7 + 4 * M * H^2 * K^2 * S^6 + 64 * K * M * H^5 * S^4

/-- Part 4 of `r02`. -/
def r02_4 (L H G K M S : R) : R :=
  144 * G^3 * K^2 * L^2 * S^6 + 336 * M * H^8 * L^2 * S^2 + 480 * L * S * G^2 * H^8
      + 864 * L * G^5 * H^2 * S^4 + 960 * S * G^2 * H^8 * L^2 + 1024 * L * M * H^8 * S^2
      + 1296 * M * G^3 * H^2 * S^5 + 1344 * G * M * H^6 * S^3 + 2448 * M * G^2 * H^4 * S^4
      + 3168 * L * G^3 * H^6 * S^2 + 3168 * L * G^4 * H^4 * S^3 + 5184 * G^5 * H^2 * L^2 * S^4

/-- Part 5 of `r02`. -/
def r02_5 (L H G K M S : R) : R :=
  6912 * G^5 * H^2 * L^4 * S^4 + 10368 * G^5 * H^2 * L^3 * S^4 + 24192 * G^4 * H^4 * L^2 * S^3
      + 27072 * G^3 * H^6 * L^2 * S^2 + 34560 * G^3 * H^6 * L^6 * S^2
      + 41472 * G^4 * H^4 * L^5 * S^3 + 69120 * G^4 * H^4 * L^3 * S^3
      + 87552 * G^4 * H^4 * L^4 * S^3 + 90720 * G^3 * H^6 * L^3 * S^2
      + 116352 * G^3 * H^6 * L^5 * S^2 + 148032 * G^3 * H^6 * L^4 * S^2
      - 168384 * G * K * H^7 * L^5 * S^2

/-- Part 6 of `r02`. -/
def r02_6 (L H G K M S : R) : R :=
  -158560 * G * K * H^7 * L^4 * S^2 - 96208 * G * K * H^7 * L^3 * S^2
      - 74880 * G * K * H^7 * L^6 * S^2 - 47296 * G * K * H^7 * L^2 * S^2
      - 38960 * G * H^4 * K^2 * L^2 * S^4 - 31872 * K * G^2 * H^5 * L^2 * S^3
      - 28736 * G * H^4 * K^2 * L^3 * S^4 - 21840 * K * L * G^2 * H^5 * S^3
      - 19976 * G * L * H^4 * K^2 * S^4 - 15840 * G * K * L * H^7 * S^2
      - 10608 * K * L * G^3 * H^3 * S^4 - 8472 * L * G^2 * H^2 * K^2 * S^5

/-- Part 7 of `r02`. -/
def r02_7 (L H G K M S : R) : R :=
  -8256 * G * M * H^6 * L^4 * S^3 - 8064 * G * M * H^6 * L^5 * S^3
      - 7824 * G^2 * H^2 * K^2 * L^2 * S^5 - 4608 * G * H^4 * K^2 * L^4 * S^4
      - 3072 * K * G^2 * H^5 * L^3 * S^3 - 2400 * K * G^3 * H^3 * L^2 * S^4
      - 1728 * H * K * L * G^4 * S^5 - 676 * G * H * L * K^3 * S^6 - 576 * K * M * H^5 * L^3 * S^4
      - 384 * K * M * H^5 * L^4 * S^4 - 192 * G^2 * H^2 * K^2 * L^3 * S^5
      - 104 * G * H * K^3 * L^2 * S^6

/-- Part 8 of `r02`. -/
def r02_8 (L H G K M S : R) : R :=
  -32 * K * M * H^5 * L^2 * S^4 + 8 * G * L * M * K^2 * S^7 + 16 * L * M * H^2 * K^2 * S^6
      + 16 * M * H^2 * K^2 * L^2 * S^6 + 208 * K * L * M * H^5 * S^4 + 240 * H * K * M * G^2 * S^6
      + 304 * G * K * M * H^3 * S^5 + 1152 * M * G^3 * H^2 * L^3 * S^5
      + 2304 * H * K * G^4 * L^3 * S^5 + 2304 * K * G^2 * H^5 * L^5 * S^3
      + 5472 * L * M * G^3 * H^2 * S^5 + 6336 * M * G^3 * H^2 * L^2 * S^5

/-- Part 9 of `r02`. -/
def r02_9 (L H G K M S : R) : R :=
  8416 * G * L * M * H^6 * S^3 + 9952 * G * M * H^6 * L^3 * S^3 + 13536 * L * M * G^2 * H^4 * S^4
      + 14976 * M * G^2 * H^4 * L^3 * S^4 + 16896 * K * G^2 * H^5 * L^4 * S^3
      + 17280 * K * G^3 * H^3 * L^4 * S^4 + 17488 * G * M * H^6 * L^2 * S^3
      + 22464 * K * G^3 * H^3 * L^3 * S^4 + 24768 * M * G^2 * H^4 * L^2 * S^4
      + 192 * G * K * M * H^3 * L^3 * S^5 + 192 * H * K * M * G^2 * L^2 * S^6
      + 576 * H * K * L * M * G^2 * S^6

/-- Part 10 of `r02`. -/
def r02_10 (L H G K M S : R) : R :=
  1136 * G * K * L * M * H^3 * S^5 + 1152 * G * K * M * H^3 * L^2 * S^5

/-- Remainder coefficient of `x × g`. -/
def r02 (L H G K M S : R) : R :=
  r02_0 L H G K M S + r02_1 L H G K M S + r02_2 L H G K M S + r02_3 L H G K M S + r02_4 L H G K M S
      + r02_5 L H G K M S + r02_6 L H G K M S + r02_7 L H G K M S + r02_8 L H G K M S
      + r02_9 L H G K M S + r02_10 L H G K M S

/-- Part 0 of `r03`. -/
def r03_0 (L H G K M S : R) : R :=
  -320 * H^11 * L^2 - 64 * L * H^11 + 1008 * H^11 * L^3 + 11488 * H^11 * L^4 + 13824 * H^11 * L^8
      + 36224 * H^11 * L^5 + 43776 * H^11 * L^7 + 56064 * H^11 * L^6 - 192 * M * H^7 * S^3
      + 48 * K * G^4 * S^6 + 192 * G * S * H^9 + 288 * H * G^5 * S^5

/-- Part 1 of `r03`. -/
def r03_1 (L H G K M S : R) : R :=
  1152 * G^2 * H^7 * S^2 + 1488 * G^4 * H^3 * S^4 + 2160 * G^3 * H^5 * S^3
      - 51840 * G^3 * H^5 * L^4 * S^3 - 42944 * G^2 * H^7 * L^4 * S^2
      - 34560 * G^3 * H^5 * L^3 * S^3 - 22656 * G^2 * H^7 * L^5 * S^2
      - 21792 * G^2 * H^7 * L^3 * S^2 - 20736 * G^3 * H^5 * L^5 * S^3
      - 14592 * G^4 * H^3 * L^3 * S^4 - 12544 * K * H^8 * L^4 * S^2 - 11008 * K * H^8 * L^5 * S^2

/-- Part 2 of `r03`. -/
def r03_2 (L H G K M S : R) : R :=
  -10368 * G^4 * H^3 * L^4 * S^4 - 7680 * M * H^7 * L^3 * S^3 - 7104 * K * H^8 * L^3 * S^2
      - 5632 * M * H^7 * L^4 * S^3 - 4992 * M * H^7 * L^2 * S^3 - 3840 * K * H^8 * L^6 * S^2
      - 3024 * G * S * H^9 * L^3 - 2000 * K * H^8 * L^2 * S^2 - 1568 * L * M * H^7 * S^3
      - 1536 * M * H^7 * L^5 * S^3 - 1152 * H * G^5 * L^3 * S^5 - 864 * G^4 * H^3 * L^2 * S^4

/-- Part 3 of `r03`. -/
def r03_3 (L H G K M S : R) : R :=
  -624 * H^5 * K^2 * L^3 * S^4 - 512 * G * M * H^5 * S^4 - 416 * H^5 * K^2 * L^4 * S^4
      - 368 * M * G^2 * H^3 * S^5 - 312 * H^5 * K^2 * L^2 * S^4 - 224 * K * L * H^8 * S^2
      - 176 * G * S * H^9 * L^2 - 96 * K * G^4 * L^2 * S^6 - 52 * L * H^5 * K^2 * S^4
      - 48 * H * M * G^3 * S^6 - 48 * K * M * H^4 * S^5 - 8 * K * M * G^2 * S^7

/-- Part 4 of `r03`. -/
def r03_4 (L H G K M S : R) : R :=
  48 * K * L * G^4 * S^6 + 156 * G * H^3 * K^2 * S^5 + 156 * H * G^2 * K^2 * S^6
      + 672 * G * K * H^6 * S^3 + 832 * G * L * S * H^9 + 864 * H * L * G^5 * S^5
      + 1152 * K * G^3 * H^2 * S^5 + 1776 * K * G^2 * H^4 * S^4 + 2592 * G^3 * H^5 * L^2 * S^3
      + 3696 * G^2 * H^7 * L^2 * S^2 + 4896 * L * G^4 * H^3 * S^4 + 5648 * L * G^2 * H^7 * S^2

/-- Part 5 of `r03`. -/
def r03_5 (L H G K M S : R) : R :=
  9072 * L * G^3 * H^5 * S^3 + 9728 * G * S * H^9 * L^4 + 25344 * G * S * H^9 * L^7
      + 46208 * G * S * H^9 * L^5 + 59136 * G * S * H^9 * L^6 - 7904 * G * M * H^5 * L^2 * S^4
      - 7872 * G * M * H^5 * L^3 * S^4 - 6976 * G * K * H^6 * L^4 * S^3
      - 6528 * G * K * H^6 * L^5 * S^3 - 3456 * K * G^2 * H^4 * L^4 * S^4
      - 3344 * G * L * M * H^5 * S^4 - 2816 * M * G^2 * H^3 * L^2 * S^5

/-- Part 6 of `r03`. -/
def r03_6 (L H G K M S : R) : R :=
  -2688 * G * M * H^5 * L^4 * S^4 - 1808 * L * M * G^2 * H^3 * S^5
      - 1344 * M * G^2 * H^3 * L^3 * S^5 - 768 * K * G^3 * H^2 * L^3 * S^5
      - 320 * K * M * H^4 * L^2 * S^5 - 224 * K * L * M * H^4 * S^5
      - 208 * G * H^3 * K^2 * L^3 * S^5 - 192 * H * L * M * G^3 * S^6
      - 192 * H * M * G^3 * L^2 * S^6 - 128 * K * M * H^4 * L^3 * S^5 - 56 * G * K * M * H^2 * S^6
      - 16 * K * L * M * G^2 * S^7

/-- Part 7 of `r03`. -/
def r03_7 (L H G K M S : R) : R :=
  312 * H * L * G^2 * K^2 * S^6 + 416 * G * H^3 * K^2 * L^2 * S^5 + 572 * G * L * H^3 * K^2 * S^5
      + 2976 * K * G^3 * H^2 * L^2 * S^5 + 3984 * K * L * G^3 * H^2 * S^5
      + 4064 * G * K * H^6 * L^3 * S^3 + 4224 * G * K * L * H^6 * S^3
      + 5312 * K * G^2 * H^4 * L^3 * S^4 + 8720 * G * K * H^6 * L^2 * S^3
      + 9152 * K * L * G^2 * H^4 * S^4 + 14720 * K * G^2 * H^4 * L^2 * S^4
      - 160 * G * K * L * M * H^2 * S^6

/-- Part 8 of `r03`. -/
def r03_8 (L H G K M S : R) : R :=
  -96 * G * K * M * H^2 * L^2 * S^6

/-- Remainder coefficient of `x × k`. -/
def r03 (L H G K M S : R) : R :=
  r03_0 L H G K M S + r03_1 L H G K M S + r03_2 L H G K M S + r03_3 L H G K M S + r03_4 L H G K M S
      + r03_5 L H G K M S + r03_6 L H G K M S + r03_7 L H G K M S + r03_8 L H G K M S

/-- Part 0 of `r04`. -/
def r04_0 (L H G K M S : R) : R :=
  -816 * G^3 * H^4 * S^4 - 448 * G^2 * H^6 * S^3 - 432 * G^4 * H^2 * S^5 - 64 * G * H^8 * S^2
      + 4 * G^2 * K^2 * S^7 + 32 * H^4 * K^2 * S^5 + 64 * L * S * H^10 + 128 * K * H^7 * S^3
      + 704 * S * H^10 * L^2 + 2304 * S * H^10 * L^7 + 3216 * S * H^10 * L^3 + 7680 * S * H^10 * L^6

/-- Part 1 of `r04`. -/
def r04_1 (L H G K M S : R) : R :=
  7808 * S * H^10 * L^4 + 10624 * S * H^10 * L^5 - 6336 * G^3 * H^4 * L^2 * S^4
      - 4176 * L * G^3 * H^4 * S^4 - 2448 * G^2 * H^6 * L^2 * S^3 - 2352 * L * G^2 * H^6 * S^3
      - 1728 * L * G^4 * H^2 * S^5 - 1728 * G^4 * H^2 * L^2 * S^5 - 1344 * G^3 * H^4 * L^3 * S^4
      - 64 * G * L * H^8 * S^2 - 48 * H * K * G^3 * S^6 + 8 * L * G^2 * K^2 * S^7

/-- Part 2 of `r04`. -/
def r04_2 (L H G K M S : R) : R :=
  36 * G * H^2 * K^2 * S^6 + 80 * H^4 * K^2 * L^3 * S^5 + 144 * K * G^2 * H^3 * S^5
      + 148 * L * H^4 * K^2 * S^5 + 208 * H^4 * K^2 * L^2 * S^5 + 320 * G * K * H^5 * S^4
      + 1056 * K * L * H^7 * S^3 + 1152 * K * H^7 * L^5 * S^3 + 2304 * G^3 * H^4 * L^4 * S^4
      + 2448 * G * H^8 * L^2 * S^2 + 3408 * K * H^7 * L^2 * S^3 + 4032 * K * H^7 * L^4 * S^3

/-- Part 3 of `r04`. -/
def r04_3 (L H G K M S : R) : R :=
  5344 * K * H^7 * L^3 * S^3 + 6112 * G^2 * H^6 * L^3 * S^3 + 8064 * G * H^8 * L^6 * S^2
      + 8064 * G^2 * H^6 * L^5 * S^3 + 12112 * G * H^8 * L^3 * S^2 + 14400 * G^2 * H^6 * L^4 * S^3
      + 22464 * G * H^8 * L^5 * S^2 + 24160 * G * H^8 * L^4 * S^2 - 48 * H * K * L * G^3 * S^6
      + 56 * G * H^2 * K^2 * L^2 * S^6 + 96 * H * K * G^3 * L^2 * S^6
      + 100 * G * L * H^2 * K^2 * S^6

/-- Part 4 of `r04`. -/
def r04_4 (L H G K M S : R) : R :=
  864 * K * L * G^2 * H^3 * S^5 + 960 * K * G^2 * H^3 * L^3 * S^5 + 1632 * K * G^2 * H^3 * L^2 * S^5
      + 2112 * G * K * H^5 * L^4 * S^4 + 2192 * G * K * L * H^5 * S^4
      + 5456 * G * K * H^5 * L^2 * S^4 + 5760 * G * K * H^5 * L^3 * S^4

/-- Remainder coefficient of `x × n`. -/
def r04 (L H G K M S : R) : R :=
  r04_0 L H G K M S + r04_1 L H G K M S + r04_2 L H G K M S + r04_3 L H G K M S + r04_4 L H G K M S

/-- Part 0 of `r12`. -/
def r12_0 (L H G K M S : R) : R :=
  128 * H^11 + 1920 * L * H^11 + 12064 * H^11 * L^2 + 18432 * H^11 * L^7 + 41344 * H^11 * L^3
      + 66048 * H^11 * L^6 + 83712 * H^11 * L^4 + 100352 * H^11 * L^5 - 3168 * G^3 * H^5 * S^3
      - 3168 * G^4 * H^3 * S^4 - 864 * H * G^5 * S^5 - 480 * G^2 * H^7 * S^2

/-- Part 1 of `r12`. -/
def r12_1 (L H G K M S : R) : R :=
  -144 * K * G^4 * S^6 + 182 * G * K^3 * S^7 + 182 * H^2 * K^3 * S^6 + 512 * G * S * H^9
      + 672 * K * H^8 * S^2 + 888 * H^5 * K^2 * S^4 - 148032 * G^3 * H^5 * L^3 * S^3
      - 116352 * G^3 * H^5 * L^4 * S^3 - 90720 * G^3 * H^5 * L^2 * S^3
      - 87552 * G^4 * H^3 * L^3 * S^4 - 69120 * G^4 * H^3 * L^2 * S^4
      - 41472 * G^4 * H^3 * L^4 * S^4

/-- Part 2 of `r12`. -/
def r12_2 (L H G K M S : R) : R :=
  -34560 * G^3 * H^5 * L^5 * S^3 - 27072 * L * G^3 * H^5 * S^3 - 24192 * L * G^4 * H^3 * S^4
      - 10368 * H * G^5 * L^2 * S^5 - 6912 * H * G^5 * L^3 * S^5 - 5184 * H * L * G^5 * S^5
      - 1200 * M * G^2 * H^3 * S^5 - 960 * L * G^2 * H^7 * S^2 - 720 * H * M * G^3 * S^6
      - 576 * K * L * G^4 * S^6 - 576 * K * G^4 * L^2 * S^6 - 480 * G * M * H^5 * S^4

/-- Part 3 of `r12`. -/
def r12_3 (L H G K M S : R) : R :=
  -120 * K * M * G^2 * S^7 + 72 * K * G^3 * H^2 * S^5 + 156 * G * K^3 * L^2 * S^7
      + 312 * H^2 * K^3 * L^3 * S^6 + 442 * G * L * K^3 * S^7 + 480 * L * M * H^7 * S^3
      + 806 * L * H^2 * K^3 * S^6 + 1040 * H^2 * K^3 * L^2 * S^6 + 1176 * H * G^2 * K^2 * S^6
      + 1560 * K * G^2 * H^4 * S^4 + 2016 * G * K * H^6 * S^3 + 2064 * G * H^3 * K^2 * S^5

/-- Part 4 of `r12`. -/
def r12_4 (L H G K M S : R) : R :=
  2304 * M * H^7 * L^6 * S^3 + 3792 * M * H^7 * L^2 * S^3 + 4608 * H^5 * K^2 * L^5 * S^4
      + 7096 * L * H^5 * K^2 * S^4 + 7904 * K * L * H^8 * S^2 + 8384 * G * L * S * H^9
      + 10368 * K * H^8 * L^7 * S^2 + 10752 * M * H^7 * L^5 * S^3 + 11520 * M * H^7 * L^3 * S^3
      + 16416 * G^2 * H^7 * L^2 * S^2 + 16512 * M * H^7 * L^4 * S^3 + 22192 * H^5 * K^2 * L^2 * S^4

/-- Part 5 of `r12`. -/
def r12_5 (L H G K M S : R) : R :=
  22464 * H^5 * K^2 * L^4 * S^4 + 33184 * H^5 * K^2 * L^3 * S^4 + 40344 * K * H^8 * L^2 * S^2
      + 55200 * G * S * H^9 * L^2 + 79488 * K * H^8 * L^6 * S^2 + 82944 * G * S * H^9 * L^7
      + 82944 * G^2 * H^7 * L^6 * S^2 + 93504 * G^2 * H^7 * L^3 * S^2 + 114120 * K * H^8 * L^3 * S^2
      + 176064 * K * H^8 * L^5 * S^2 + 188800 * K * H^8 * L^4 * S^2 + 193408 * G * S * H^9 * L^3

/-- Part 6 of `r12`. -/
def r12_6 (L H G K M S : R) : R :=
  205440 * G^2 * H^7 * L^4 * S^2 + 209664 * G^2 * H^7 * L^5 * S^2 + 304128 * G * S * H^9 * L^6
      + 393856 * G * S * H^9 * L^4 + 469248 * G * S * H^9 * L^5 - 13536 * K * G^3 * H^2 * L^3 * S^5
      - 13056 * M * G^2 * H^3 * L^2 * S^5 - 10656 * K * G^3 * H^2 * L^2 * S^5
      - 9984 * M * G^2 * H^3 * L^3 * S^5 - 6720 * L * M * G^2 * H^3 * S^5
      - 5184 * K * G^2 * H^4 * L^5 * S^4 - 4080 * G * M * H^5 * L^2 * S^4

/-- Part 7 of `r12`. -/
def r12_7 (L H G K M S : R) : R :=
  -4032 * H * M * G^3 * L^2 * S^6 - 4032 * K * G^2 * H^4 * L^4 * S^4
      - 3456 * K * G^3 * H^2 * L^4 * S^5 - 3168 * H * L * M * G^3 * S^6
      - 2592 * G * L * M * H^5 * S^4 - 2304 * M * G^2 * H^3 * L^4 * S^5
      - 2232 * K * L * G^3 * H^2 * S^5 - 1152 * H * M * G^3 * L^3 * S^6
      - 288 * G * M * H^5 * L^3 * S^4 - 288 * K * L * M * G^2 * S^7 - 120 * G * K * M * H^2 * S^6
      - 96 * K * M * G^2 * L^2 * S^7

/-- Part 8 of `r12`. -/
def r12_8 (L H G K M S : R) : R :=
  120 * K * L * M * H^4 * S^5 + 192 * K * M * H^4 * L^4 * S^5 + 528 * K * M * H^4 * L^2 * S^5
      + 672 * K * M * H^4 * L^3 * S^5 + 1152 * G * M * H^5 * L^5 * S^4
      + 1584 * H * G^2 * K^2 * L^3 * S^6 + 3264 * G * M * H^5 * L^4 * S^4
      + 4704 * H * L * G^2 * K^2 * S^6 + 5472 * G * H^3 * K^2 * L^4 * S^5
      + 5496 * H * G^2 * K^2 * L^2 * S^6 + 8424 * K * L * G^2 * H^4 * S^4
      + 8592 * K * G^2 * H^4 * L^3 * S^4

/-- Part 9 of `r12`. -/
def r12_9 (L H G K M S : R) : R :=
  8640 * G * K * H^6 * L^6 * S^3 + 12376 * G * L * H^3 * K^2 * S^5
      + 15264 * K * G^2 * H^4 * L^2 * S^4 + 18608 * G * K * L * H^6 * S^3
      + 22656 * G * H^3 * K^2 * L^3 * S^5 + 26456 * G * H^3 * K^2 * L^2 * S^5
      + 72872 * G * K * H^6 * L^2 * S^3 + 87264 * G * K * H^6 * L^5 * S^3
      + 152360 * G * K * H^6 * L^3 * S^3 + 171312 * G * K * H^6 * L^4 * S^3
      - 408 * G * K * L * M * H^2 * S^6 - 384 * G * K * M * H^2 * L^2 * S^6

/-- Part 10 of `r12`. -/
def r12_10 (L H G K M S : R) : R :=
  -96 * G * K * M * H^2 * L^3 * S^6

/-- Remainder coefficient of `h × g`. -/
def r12 (L H G K M S : R) : R :=
  r12_0 L H G K M S + r12_1 L H G K M S + r12_2 L H G K M S + r12_3 L H G K M S + r12_4 L H G K M S
      + r12_5 L H G K M S + r12_6 L H G K M S + r12_7 L H G K M S + r12_8 L H G K M S
      + r12_9 L H G K M S + r12_10 L H G K M S

/-- Part 0 of `r13`. -/
def r13_0 (L H G K M S : R) : R :=
  64 * S * H^10 - 56064 * S * H^10 * L^5 - 43776 * S * H^10 * L^6 - 36224 * S * H^10 * L^4
      - 13824 * S * H^10 * L^7 - 11488 * S * H^10 * L^3 - 1008 * S * H^10 * L^2
      - 104 * G^2 * K^2 * S^7 + 52 * H^4 * K^2 * S^5 + 160 * M * H^6 * S^4 + 224 * K * H^7 * S^3
      + 320 * L * S * H^10

/-- Part 1 of `r13`. -/
def r13_1 (L H G K M S : R) : R :=
  512 * G * H^8 * S^2 + 528 * G^3 * H^4 * S^4 + 976 * G^2 * H^6 * S^3 - 67712 * G * H^8 * L^5 * S^2
      - 42240 * G * H^8 * L^6 * S^2 - 38400 * G * H^8 * L^4 * S^2 - 10176 * G^2 * H^6 * L^5 * S^3
      - 6912 * G * H^8 * L^7 * S^2 - 5760 * G^2 * H^6 * L^6 * S^3 - 640 * K * G^2 * H^3 * S^5
      - 624 * H * K * G^3 * S^6 - 260 * L * G^2 * K^2 * S^7

/-- Part 2 of `r13`. -/
def r13_2 (L H G K M S : R) : R :=
  -104 * G^2 * K^2 * L^2 * S^7 - 52 * G * H^2 * K^2 * S^6 + 40 * K * M * H^3 * S^6
      + 208 * G * K * H^5 * S^4 + 240 * M * G^2 * H^2 * S^6 + 312 * L * H^4 * K^2 * S^5
      + 400 * G * M * H^4 * S^5 + 416 * H^4 * K^2 * L^3 * S^5 + 624 * H^4 * K^2 * L^2 * S^5
      + 768 * M * H^6 * L^5 * S^4 + 1264 * L * M * H^6 * S^4 + 1584 * L * G^4 * H^2 * S^5

/-- Part 3 of `r13`. -/
def r13_3 (L H G K M S : R) : R :=
  1744 * G * H^8 * L^3 * S^2 + 2000 * K * L * H^7 * S^3 + 2304 * G^4 * H^2 * L^4 * S^5
      + 3456 * G^3 * H^4 * L^5 * S^4 + 3584 * M * H^6 * L^4 * S^4 + 3840 * K * H^7 * L^5 * S^3
      + 3840 * M * H^6 * L^2 * S^4 + 4128 * G * L * H^8 * S^2 + 5504 * M * H^6 * L^3 * S^4
      + 6192 * L * G^3 * H^4 * S^4 + 6912 * G^4 * H^2 * L^2 * S^5 + 7104 * K * H^7 * L^2 * S^3

/-- Part 4 of `r13`. -/
def r13_4 (L H G K M S : R) : R :=
  8640 * G^4 * H^2 * L^3 * S^5 + 8704 * L * G^2 * H^6 * S^3 + 10640 * G * H^8 * L^2 * S^2
      + 11008 * K * H^7 * L^4 * S^3 + 12544 * K * H^7 * L^3 * S^3 + 15392 * G^2 * H^6 * L^4 * S^3
      + 23040 * G^3 * H^4 * L^4 * S^4 + 23328 * G^3 * H^4 * L^2 * S^4
      + 28416 * G^2 * H^6 * L^2 * S^3 + 36768 * G^3 * H^4 * L^3 * S^4
      + 39344 * G^2 * H^6 * L^3 * S^3 - 9792 * K * G^2 * H^3 * L^3 * S^5

/-- Part 5 of `r13`. -/
def r13_5 (L H G K M S : R) : R :=
  -9424 * K * G^2 * H^3 * L^2 * S^5 - 4608 * G * K * H^5 * L^4 * S^4
      - 4000 * K * L * G^2 * H^3 * S^5 - 3648 * K * G^2 * H^3 * L^4 * S^5
      - 3120 * H * K * G^3 * L^2 * S^6 - 3072 * G * K * H^5 * L^5 * S^4
      - 2544 * H * K * L * G^3 * S^6 - 1056 * H * K * G^3 * L^3 * S^6
      - 416 * G * H^2 * K^2 * L^2 * S^6 - 384 * G * K * H^5 * L^3 * S^4
      - 260 * G * L * H^2 * K^2 * S^6 - 208 * G * H^2 * K^2 * L^3 * S^6

/-- Part 6 of `r13`. -/
def r13_6 (L H G K M S : R) : R :=
  40 * G * H * K * M * S^7 + 64 * K * M * H^3 * L^3 * S^6 + 176 * K * L * M * H^3 * S^6
      + 224 * K * M * H^3 * L^2 * S^6 + 384 * M * G^2 * H^2 * L^3 * S^6
      + 1056 * L * M * G^2 * H^2 * S^6 + 1152 * G * M * H^4 * L^4 * S^5
      + 1312 * G * K * L * H^5 * S^4 + 1344 * M * G^2 * H^2 * L^2 * S^6
      + 2368 * G * K * H^5 * L^2 * S^4 + 2480 * G * L * M * H^4 * S^5
      + 4672 * G * M * H^4 * L^3 * S^5

/-- Part 7 of `r13`. -/
def r13_7 (L H G K M S : R) : R :=
  5408 * G * M * H^4 * L^2 * S^5 + 32 * G * H * K * M * L^2 * S^7 + 96 * G * H * K * L * M * S^7

/-- Remainder coefficient of `h × k`. -/
def r13 (L H G K M S : R) : R :=
  r13_0 L H G K M S + r13_1 L H G K M S + r13_2 L H G K M S + r13_3 L H G K M S + r13_4 L H G K M S
      + r13_5 L H G K M S + r13_6 L H G K M S + r13_7 L H G K M S

/-- Part 0 of `r14`. -/
def r14_0 (L H G K M S : R) : R :=
  -64 * H^9 * S^2 - 10624 * H^9 * L^4 * S^2 - 7808 * H^9 * L^3 * S^2 - 7680 * H^9 * L^5 * S^2
      - 3216 * H^9 * L^2 * S^2 - 2304 * H^9 * L^6 * S^2 - 704 * L * H^9 * S^2 - 256 * G * H^7 * S^3
      - 144 * G^2 * H^5 * S^4 - 128 * K * H^6 * S^4 - 28 * H^3 * K^2 * S^6 + 48 * K * G^3 * S^7

/-- Part 1 of `r14`. -/
def r14_1 (L H G K M S : R) : R :=
  288 * H * G^4 * S^6 + 336 * G^3 * H^3 * S^5 - 22560 * G * H^7 * L^4 * S^3
      - 21488 * G * H^7 * L^3 * S^3 - 10560 * G * H^7 * L^5 * S^3 - 10512 * G * H^7 * L^2 * S^3
      - 9360 * G^2 * H^5 * L^3 * S^4 - 5952 * G^2 * H^5 * L^4 * S^4 - 5760 * G^2 * H^5 * L^2 * S^4
      - 4336 * K * H^6 * L^3 * S^4 - 3048 * K * H^6 * L^2 * S^4 - 2784 * K * H^6 * L^4 * S^4

/-- Part 2 of `r14`. -/
def r14_2 (L H G K M S : R) : R :=
  -2592 * G * L * H^7 * S^3 - 1536 * L * G^2 * H^5 * S^4 - 1152 * G * H^7 * L^6 * S^3
      - 1008 * K * L * H^6 * S^4 - 576 * K * H^6 * L^5 * S^4 - 576 * G^2 * H^5 * L^5 * S^4
      - 320 * G * K * H^4 * S^5 - 160 * H^3 * K^2 * L^2 * S^6 - 144 * K * G^2 * H^2 * S^6
      - 124 * L * H^3 * K^2 * S^6 - 48 * H^3 * K^2 * L^3 * S^6 - 28 * G * H * K^2 * S^7

/-- Part 3 of `r14`. -/
def r14_3 (L H G K M S : R) : R :=
  48 * K * G^3 * L^2 * S^7 + 120 * K * L * G^3 * S^7 + 576 * H * G^4 * L^3 * S^6
      + 1152 * G^3 * H^3 * L^4 * S^5 + 1296 * H * L * G^4 * S^6 + 1728 * H * G^4 * L^2 * S^6
      + 1872 * L * G^3 * H^3 * S^5 + 3264 * G^3 * H^3 * L^3 * S^5 + 3744 * G^3 * H^3 * L^2 * S^5
      - 4496 * G * K * H^4 * L^2 * S^5 - 3936 * G * K * H^4 * L^3 * S^5
      - 2024 * G * K * L * H^4 * S^5

/-- Part 4 of `r14`. -/
def r14_4 (L H G K M S : R) : R :=
  -960 * G * K * H^4 * L^4 * S^5 - 888 * K * G^2 * H^2 * L^2 * S^6 - 672 * K * L * G^2 * H^2 * S^6
      - 240 * K * G^2 * H^2 * L^3 * S^6 - 68 * G * H * L * K^2 * S^7 - 24 * G * H * K^2 * L^2 * S^7

/-- Remainder coefficient of `h × n`. -/
def r14 (L H G K M S : R) : R :=
  r14_0 L H G K M S + r14_1 L H G K M S + r14_2 L H G K M S + r14_3 L H G K M S + r14_4 L H G K M S

/-- Part 0 of `r23`. -/
def r23_0 (L H G K M S : R) : R :=
  96 * H^9 * S^2 + 24 * K * G^3 * S^7 + 78 * H^3 * K^2 * S^6 + 80 * M * H^5 * S^5
      + 144 * H * G^4 * S^6 + 336 * K * H^6 * S^4 + 576 * G * H^7 * S^3 + 744 * G^3 * H^3 * S^5
      + 768 * L * H^9 * S^2 + 1080 * G^2 * H^5 * S^4 + 2744 * H^9 * L^2 * S^2
      + 3456 * H^9 * L^7 * S^2

/-- Part 1 of `r23`. -/
def r23_1 (L H G K M S : R) : R :=
  6552 * H^9 * L^3 * S^2 + 11904 * H^9 * L^6 * S^2 + 12288 * H^9 * L^4 * S^2
      + 16192 * H^9 * L^5 * S^2 - 2880 * G^2 * H^5 * L^4 * S^4 - 1728 * G^2 * H^5 * L^5 * S^4
      - 1152 * G^3 * H^3 * L^4 * S^5 - 288 * G^3 * H^3 * L^3 * S^5 + 20 * G * K * M * S^8
      + 20 * K * M * H^2 * S^7 + 48 * K * L * G^3 * S^7 + 78 * G * H * K^2 * S^7

/-- Part 2 of `r23`. -/
def r23_2 (L H G K M S : R) : R :=
  104 * H^3 * K^2 * L^3 * S^6 + 120 * H * M * G^2 * S^7 + 192 * M * H^5 * L^4 * S^5
      + 200 * G * M * H^3 * S^6 + 338 * L * H^3 * K^2 * S^6 + 416 * H^3 * K^2 * L^2 * S^6
      + 472 * L * M * H^5 * S^5 + 576 * H * L * G^4 * S^6 + 576 * H * G^4 * L^2 * S^6
      + 576 * K * G^2 * H^2 * S^6 + 800 * M * H^5 * L^3 * S^5 + 888 * G * K * H^4 * S^5

/-- Part 3 of `r23`. -/
def r23_3 (L H G K M S : R) : R :=
  976 * M * H^5 * L^2 * S^5 + 1536 * K * H^6 * L^5 * S^4 + 2552 * K * L * H^6 * S^4
      + 2880 * G * H^7 * L^6 * S^3 + 3192 * L * G^3 * H^3 * S^5 + 3552 * G^3 * H^3 * L^2 * S^5
      + 3888 * G * L * H^7 * S^3 + 4656 * G^2 * H^5 * L^3 * S^4 + 5880 * L * G^2 * H^5 * S^4
      + 7104 * K * H^6 * L^4 * S^4 + 7568 * K * H^6 * L^2 * S^4 + 7968 * G * H^7 * L^5 * S^3

/-- Part 4 of `r23`. -/
def r23_4 (L H G K M S : R) : R :=
  10088 * G * H^7 * L^2 * S^3 + 10272 * G^2 * H^5 * L^2 * S^4 + 10784 * K * H^6 * L^3 * S^4
      + 11600 * G * H^7 * L^4 * S^3 + 13400 * G * H^7 * L^3 * S^3 + 8 * G * K * L * M * S^8
      + 16 * K * M * H^2 * L^2 * S^7 + 48 * K * L * M * H^2 * S^7 + 52 * G * H * K^2 * L^2 * S^7
      + 96 * H * M * G^2 * L^2 * S^7 + 182 * G * H * L * K^2 * S^7 + 288 * G * M * H^3 * L^3 * S^6

/-- Part 5 of `r23`. -/
def r23_5 (L H G K M S : R) : R :=
  288 * H * L * M * G^2 * S^7 + 528 * K * G^2 * H^2 * L^3 * S^6 + 840 * G * L * M * H^3 * S^6
      + 1024 * G * M * H^3 * L^2 * S^6 + 1824 * G * K * H^4 * L^4 * S^5
      + 2256 * K * L * G^2 * H^2 * S^6 + 2472 * K * G^2 * H^2 * L^2 * S^6
      + 5144 * G * K * L * H^4 * S^5 + 8448 * G * K * H^4 * L^3 * S^5
      + 10504 * G * K * H^4 * L^2 * S^5

/-- Remainder coefficient of `g × k`. -/
def r23 (L H G K M S : R) : R :=
  r23_0 L H G K M S + r23_1 L H G K M S + r23_2 L H G K M S + r23_3 L H G K M S + r23_4 L H G K M S
      + r23_5 L H G K M S

/-- Part 0 of `r24`. -/
def r24_0 (L H G K M S : R) : R :=
  -32 * H^8 * S^3 - 408 * G^2 * H^4 * S^5 - 264 * H^8 * L^2 * S^3 - 224 * G * H^6 * S^4
      - 216 * G^3 * H^2 * S^6 - 192 * L * H^8 * S^3 - 64 * K * H^5 * S^5 - 14 * G * K^2 * S^8
      - 14 * H^2 * K^2 * S^7 + 536 * H^8 * L^3 * S^3 + 576 * H^8 * L^6 * S^3
      + 1824 * H^8 * L^5 * S^3

/-- Part 1 of `r24`. -/
def r24_1 (L H G K M S : R) : R :=
  1872 * H^8 * L^4 * S^3 - 4560 * G^2 * H^4 * L^2 * S^5 - 3464 * G * H^6 * L^2 * S^4
      - 3360 * G^2 * H^4 * L^3 * S^5 - 3288 * G * H^6 * L^3 * S^4 - 2328 * L * G^2 * H^4 * S^5
      - 1472 * G * L * H^6 * S^4 - 1152 * G^3 * H^2 * L^2 * S^6 - 936 * L * G^3 * H^2 * S^6
      - 768 * G * H^6 * L^4 * S^4 - 664 * K * H^5 * L^2 * S^5 - 576 * G^2 * H^4 * L^4 * S^5

/-- Part 2 of `r24`. -/
def r24_2 (L H G K M S : R) : R :=
  -480 * K * H^5 * L^3 * S^5 - 352 * K * L * H^5 * S^5 - 288 * G^3 * H^2 * L^3 * S^6
      - 184 * G * K * H^3 * S^6 - 120 * H * K * G^2 * S^7 - 96 * K * H^5 * L^4 * S^5
      - 34 * L * H^2 * K^2 * S^7 - 12 * H^2 * K^2 * L^2 * S^7 - 6 * G * L * K^2 * S^8
      + 288 * G * H^6 * L^5 * S^4 - 888 * G * K * H^3 * L^2 * S^6 - 752 * G * K * L * H^3 * S^6

/-- Part 3 of `r24`. -/
def r24_3 (L H G K M S : R) : R :=
  -288 * H * K * L * G^2 * S^7 - 240 * G * K * H^3 * L^3 * S^6 - 96 * H * K * G^2 * L^2 * S^7

/-- Remainder coefficient of `g × n`. -/
def r24 (L H G K M S : R) : R :=
  r24_0 L H G K M S + r24_1 L H G K M S + r24_2 L H G K M S + r24_3 L H G K M S

/-- Part 0 of `r34`. -/
def r34_0 (L H G K M S : R) : R :=
  32 * H^7 * S^4 + 8 * K * G^2 * S^8 + 8 * K * H^4 * S^6 + 48 * H * G^3 * S^7 + 112 * G * H^5 * S^5
      + 128 * G^2 * H^3 * S^6 + 192 * H^7 * L^5 * S^4 + 256 * L * H^7 * S^4 + 792 * H^7 * L^2 * S^4
      + 800 * H^7 * L^4 * S^4 + 1168 * H^7 * L^3 * S^4 + 4 * K * L * G^2 * S^8

/-- Part 1 of `r34`. -/
def r34_1 (L H G K M S : R) : R :=
  16 * G * K * H^2 * S^7 + 16 * K * H^4 * L^3 * S^6 + 36 * K * L * H^4 * S^6
      + 48 * H * G^3 * L^2 * S^7 + 48 * K * H^4 * L^2 * S^6 + 120 * H * L * G^3 * S^7
      + 240 * G^2 * H^3 * L^3 * S^6 + 384 * G * H^5 * L^4 * S^5 + 560 * L * G^2 * H^3 * S^6
      + 696 * G * L * H^5 * S^5 + 728 * G^2 * H^3 * L^2 * S^6 + 1376 * G * H^5 * L^3 * S^5

/-- Part 2 of `r34`. -/
def r34_2 (L H G K M S : R) : R :=
  1536 * G * H^5 * L^2 * S^5 + 16 * G * K * H^2 * L^2 * S^7 + 40 * G * K * L * H^2 * S^7

/-- Remainder coefficient of `k × n`. -/
def r34 (L H G K M S : R) : R :=
  r34_0 L H G K M S + r34_1 L H G K M S + r34_2 L H G K M S

/-- `a = S ∇Q1 − (4L+4) Q1 x` in the frame. -/
def aC (L H G K M S : R) : Fin 5 → R :=
  S • dQ1 L H G K M S - ((4 * L + 4) * Q1 L H G S) • ![1, 0, 0, 0, 0]

/-- `b = S ∇P1 − (6L+7) P1 x` in the frame. -/
def bC (L H G K M S : R) : Fin 5 → R :=
  S • dP1 L H G K M S - ((6 * L + 7) * P1 L H G K S) • ![1, 0, 0, 0, 0]

/-- `c = S ∇W1 − (8L+10) W1 x` in the frame. -/
def cC (L H G K M S : R) : Fin 5 → R :=
  S • dW1 L H G K M S - ((8 * L + 10) * W1 L H G K M S) • ![1, 0, 0, 0, 0]

/-- `u = 2(L+2) Q1 b − (3L+7) P1 a`. -/
def uC (L H G K M S : R) : Fin 5 → R :=
  (2 * (L + 2) * Q1 L H G S) • bC L H G K M S - ((3 * L + 7) * P1 L H G K S) • aC L H G K M S

/-- `w = W1 P1 a − 2 Q1 W1 b + P1 Q1 c`. -/
def wC (L H G K M S : R) : Fin 5 → R :=
  (W1 L H G K M S * P1 L H G K S) • aC L H G K M S -
    (2 * Q1 L H G S * W1 L H G K M S) • bC L H G K M S +
    (P1 L H G K S * Q1 L H G S) • cC L H G K M S

/-- The constant `c₀ = −32 (2L+1)⁴ (3L+2)² (4L+1)`. -/
def c0 (L : R) : R := -32 * (2 * L + 1) ^ 4 * (3 * L + 2) ^ 2 * (4 * L + 1)

set_option maxHeartbeats 4000000 in
-- `ring` normalises products of polynomials with several hundred monomials.
theorem pair01 (L H G K M S : R) :
    uC L H G K M S 0 * wC L H G K M S 1 - uC L H G K M S 1 * wC L H G K M S 0 =
      S ^ 2 * (c0 L * H ^ 11 * (-(2 * (L - 1) * G)) + S * r01 L H G K M S) := by
  simp only [uC, wC, aC, bC, cC, dQ1, dP1, dW1, Q1, P1, W1, c0, r01, r01_0, r01_1, r01_2, r01_3,
    r01_4, r01_5, r01_6, r01_7, r01_8, r01_9, r01_10, r01_11, r01_12, r01_13, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons]
  set_option maxRecDepth 100000 in
  ring

set_option maxHeartbeats 4000000 in
-- `ring` normalises products of polynomials with several hundred monomials.
theorem pair02 (L H G K M S : R) :
    uC L H G K M S 0 * wC L H G K M S 2 - uC L H G K M S 2 * wC L H G K M S 0 =
      S ^ 2 * (c0 L * H ^ 11 * (L * H) + S * r02 L H G K M S) := by
  simp only [uC, wC, aC, bC, cC, dQ1, dP1, dW1, Q1, P1, W1, c0, r02, r02_0, r02_1, r02_2, r02_3,
    r02_4, r02_5, r02_6, r02_7, r02_8, r02_9, r02_10, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  set_option maxRecDepth 100000 in
  ring

set_option maxHeartbeats 4000000 in
-- `ring` normalises products of polynomials with several hundred monomials.
theorem pair03 (L H G K M S : R) :
    uC L H G K M S 0 * wC L H G K M S 3 - uC L H G K M S 3 * wC L H G K M S 0 =
      S ^ 2 * (S * r03 L H G K M S) := by
  simp only [uC, wC, aC, bC, cC, dQ1, dP1, dW1, Q1, P1, W1, r03, r03_0, r03_1, r03_2, r03_3, r03_4,
    r03_5, r03_6, r03_7, r03_8, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  set_option maxRecDepth 100000 in
  ring

set_option maxHeartbeats 4000000 in
-- `ring` normalises products of polynomials with several hundred monomials.
theorem pair04 (L H G K M S : R) :
    uC L H G K M S 0 * wC L H G K M S 4 - uC L H G K M S 4 * wC L H G K M S 0 =
      S ^ 2 * (S * r04 L H G K M S) := by
  simp only [uC, wC, aC, bC, cC, dQ1, dP1, dW1, Q1, P1, W1, r04, r04_0, r04_1, r04_2, r04_3, r04_4,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]
  set_option maxRecDepth 100000 in
  ring

set_option maxHeartbeats 4000000 in
-- `ring` normalises products of polynomials with several hundred monomials.
theorem pair12 (L H G K M S : R) :
    uC L H G K M S 1 * wC L H G K M S 2 - uC L H G K M S 2 * wC L H G K M S 1 =
      S ^ 2 * (S * r12 L H G K M S) := by
  simp only [uC, wC, aC, bC, cC, dQ1, dP1, dW1, Q1, P1, W1, r12, r12_0, r12_1, r12_2, r12_3, r12_4,
    r12_5, r12_6, r12_7, r12_8, r12_9, r12_10, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  set_option maxRecDepth 100000 in
  ring

set_option maxHeartbeats 4000000 in
-- `ring` normalises products of polynomials with several hundred monomials.
theorem pair13 (L H G K M S : R) :
    uC L H G K M S 1 * wC L H G K M S 3 - uC L H G K M S 3 * wC L H G K M S 1 =
      S ^ 2 * (S * r13 L H G K M S) := by
  simp only [uC, wC, aC, bC, cC, dQ1, dP1, dW1, Q1, P1, W1, r13, r13_0, r13_1, r13_2, r13_3, r13_4,
    r13_5, r13_6, r13_7, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  set_option maxRecDepth 100000 in
  ring

set_option maxHeartbeats 4000000 in
-- `ring` normalises products of polynomials with several hundred monomials.
theorem pair14 (L H G K M S : R) :
    uC L H G K M S 1 * wC L H G K M S 4 - uC L H G K M S 4 * wC L H G K M S 1 =
      S ^ 2 * (S * r14 L H G K M S) := by
  simp only [uC, wC, aC, bC, cC, dQ1, dP1, dW1, Q1, P1, W1, r14, r14_0, r14_1, r14_2, r14_3, r14_4,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]
  set_option maxRecDepth 100000 in
  ring

set_option maxHeartbeats 4000000 in
-- `ring` normalises products of polynomials with several hundred monomials.
theorem pair23 (L H G K M S : R) :
    uC L H G K M S 2 * wC L H G K M S 3 - uC L H G K M S 3 * wC L H G K M S 2 =
      S ^ 2 * (S * r23 L H G K M S) := by
  simp only [uC, wC, aC, bC, cC, dQ1, dP1, dW1, Q1, P1, W1, r23, r23_0, r23_1, r23_2, r23_3, r23_4,
    r23_5, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]
  set_option maxRecDepth 100000 in
  ring

set_option maxHeartbeats 4000000 in
-- `ring` normalises products of polynomials with several hundred monomials.
theorem pair24 (L H G K M S : R) :
    uC L H G K M S 2 * wC L H G K M S 4 - uC L H G K M S 4 * wC L H G K M S 2 =
      S ^ 2 * (S * r24 L H G K M S) := by
  simp only [uC, wC, aC, bC, cC, dQ1, dP1, dW1, Q1, P1, W1, r24, r24_0, r24_1, r24_2, r24_3,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]
  set_option maxRecDepth 100000 in
  ring

set_option maxHeartbeats 4000000 in
-- `ring` normalises products of polynomials with several hundred monomials.
theorem pair34 (L H G K M S : R) :
    uC L H G K M S 3 * wC L H G K M S 4 - uC L H G K M S 4 * wC L H G K M S 3 =
      S ^ 2 * (S * r34 L H G K M S) := by
  simp only [uC, wC, aC, bC, cC, dQ1, dP1, dW1, Q1, P1, W1, r34, r34_0, r34_1, r34_2, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons]
  set_option maxRecDepth 100000 in
  ring

/-! ## Vectors in the frame -/

/-- The vector with coefficients `c` in the frame `v`. -/
def lc (c : Fin 5 → R) (v : Fin 5 → Fin 3 → R) : Fin 3 → R := ∑ j, c j • v j

/-- Bilinear expansion of a cross product of two frame vectors. -/
theorem cross_lc (a b : Fin 5 → R) (v : Fin 5 → Fin 3 → R) :
    lc a v ⨯₃ lc b v =
      (a 0 * b 1 - a 1 * b 0) • (v 0 ⨯₃ v 1) + (a 0 * b 2 - a 2 * b 0) • (v 0 ⨯₃ v 2) +
      (a 0 * b 3 - a 3 * b 0) • (v 0 ⨯₃ v 3) + (a 0 * b 4 - a 4 * b 0) • (v 0 ⨯₃ v 4) +
      (a 1 * b 2 - a 2 * b 1) • (v 1 ⨯₃ v 2) + (a 1 * b 3 - a 3 * b 1) • (v 1 ⨯₃ v 3) +
      (a 1 * b 4 - a 4 * b 1) • (v 1 ⨯₃ v 4) + (a 2 * b 3 - a 3 * b 2) • (v 2 ⨯₃ v 3) +
      (a 2 * b 4 - a 4 * b 2) • (v 2 ⨯₃ v 4) + (a 3 * b 4 - a 4 * b 3) • (v 3 ⨯₃ v 4) := by
  ext i
  fin_cases i <;> simp [lc, Fin.sum_univ_five, cross_apply] <;> ring

/-- The remainder vector `R` of `cross_u_w`. -/
def remainder (L H G K M S : R) (v : Fin 5 → Fin 3 → R) : Fin 3 → R :=
  r01 L H G K M S • (v 0 ⨯₃ v 1) + r02 L H G K M S • (v 0 ⨯₃ v 2) +
    r03 L H G K M S • (v 0 ⨯₃ v 3) + r04 L H G K M S • (v 0 ⨯₃ v 4) +
    r12 L H G K M S • (v 1 ⨯₃ v 2) + r13 L H G K M S • (v 1 ⨯₃ v 3) +
    r14 L H G K M S • (v 1 ⨯₃ v 4) + r23 L H G K M S • (v 2 ⨯₃ v 3) +
    r24 L H G K M S • (v 2 ⨯₃ v 4) + r34 L H G K M S • (v 3 ⨯₃ v 4)

/-- **The identity behind (13).** `u × w = S² (c₀ H¹¹ (x × Θ) + S R)` with
`Θ = L H ∇G − 2(L−1) G ∇H`, a ring identity in the frame `v = (x, ∇H, ∇G, ∇K, ∇M)`. -/
theorem cross_u_w (L H G K M S : R) (v : Fin 5 → Fin 3 → R) :
    lc (uC L H G K M S) v ⨯₃ lc (wC L H G K M S) v =
      S ^ 2 • ((c0 L * H ^ 11) • (v 0 ⨯₃ ((L * H) • v 2 - (2 * (L - 1) * G) • v 1)) +
        S • remainder L H G K M S v) := by
  rw [cross_lc, pair01, pair02, pair03, pair04, pair12, pair13, pair14, pair23, pair24, pair34]
  ext i
  simp only [remainder, map_sub, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-! ## Dot-product relations -/

/-- Expansion of a dot product with a frame vector. -/
theorem dot_lc (u : Fin 3 → R) (c : Fin 5 → R) (x h g k n : Fin 3 → R) :
    u ⬝ᵥ lc c ![x, h, g, k, n] =
      c 0 * (u ⬝ᵥ x) + c 1 * (u ⬝ᵥ h) + c 2 * (u ⬝ᵥ g) + c 3 * (u ⬝ᵥ k) + c 4 * (u ⬝ᵥ n) := by
  simp [lc, Fin.sum_univ_five, dotProduct_add, dotProduct_smul]

/-- `V = S ∇H − m H x`, the field `B` up to the factor `S^(−(m+2)/2)`. -/
abbrev Vv (L H S : R) (x h : Fin 3 → R) : Fin 3 → R := S • h - ((2 * L + 1) * H) • x

theorem dot_V {L H S : R} {x h : Fin 3 → R} (u : Fin 3 → R) :
    Vv L H S x h ⬝ᵥ u = S * (h ⬝ᵥ u) - (2 * L + 1) * H * (x ⬝ᵥ u) := by
  simp [Vv, sub_dotProduct, smul_dotProduct, mul_assoc]

section Relations

variable {L H G K M S : R} {x h g k n : Fin 3 → R}
  (hS : x ⬝ᵥ x = S) (hxh : x ⬝ᵥ h = L * H) (hxg : x ⬝ᵥ g = (2 * L - 2) * G)
  (hxk : x ⬝ᵥ k = (3 * L - 4) * K) (hxn : x ⬝ᵥ n = (4 * L - 6) * M)
  (hG : h ⬝ᵥ h = G) (hK : h ⬝ᵥ g = K) (hM : h ⬝ᵥ k = M)
include hS hxh hxg hxk hxn hG hK hM

omit hxg hxk hxn hK hM in
theorem dot_V_V : Vv L H S x h ⬝ᵥ Vv L H S x h = S * Q1 L H G S := by
  have hhx : h ⬝ᵥ x = L * H := by rw [dotProduct_comm, hxh]
  simp only [Vv, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hS,
    hxh, hG, hhx, Q1]
  ring

theorem dot_V_a : Vv L H S x h ⬝ᵥ lc (aC L H G K M S) ![x, h, g, k, n] = S * P1 L H G K S := by
  rw [dot_V, dot_lc, dot_lc]
  simp only [dotProduct_comm h x, hS, hxh, hxg, hxk, hxn, hG, hK, hM, aC, dQ1, Q1, P1,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons]
  ring

theorem dot_V_b :
    2 * (Vv L H S x h ⬝ᵥ lc (bC L H G K M S) ![x, h, g, k, n]) = S * W1 L H G K M S := by
  rw [dot_V, dot_lc, dot_lc]
  simp only [dotProduct_comm h x, hS, hxh, hxg, hxk, hxn, hG, hK, hM, bC, dP1, P1, W1,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons]
  ring

omit hG hK hM in
theorem dot_x_a :
    x ⬝ᵥ lc (aC L H G K M S) ![x, h, g, k, n] = -(2 * (L + 2)) * S * Q1 L H G S := by
  rw [dot_lc]
  simp only [hS, hxh, hxg, hxk, hxn, aC, dQ1, Q1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  ring

omit hG hK hM in
theorem dot_x_b :
    x ⬝ᵥ lc (bC L H G K M S) ![x, h, g, k, n] = -(3 * L + 7) * S * P1 L H G K S := by
  rw [dot_lc]
  simp only [hS, hxh, hxg, hxk, hxn, bC, dP1, P1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  ring

omit hG hK hM in
theorem dot_x_c :
    x ⬝ᵥ lc (cC L H G K M S) ![x, h, g, k, n] = -(4 * L + 10) * S * W1 L H G K M S := by
  rw [dot_lc]
  simp only [hS, hxh, hxg, hxk, hxn, cC, dW1, W1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  ring

end Relations

/-! ## From the rank form to `u × w` -/

/-- `u` as a combination of `a, b`. -/
theorem lc_uC (L H G K M S : R) (v : Fin 5 → Fin 3 → R) :
    lc (uC L H G K M S) v = (2 * (L + 2) * Q1 L H G S) • lc (bC L H G K M S) v -
      ((3 * L + 7) * P1 L H G K S) • lc (aC L H G K M S) v := by
  ext i
  simp [lc, uC, Finset.sum_apply, Fin.sum_univ_five]
  ring

/-- `w` as a combination of `a, b, c`. -/
theorem lc_wC (L H G K M S : R) (v : Fin 5 → Fin 3 → R) :
    lc (wC L H G K M S) v = (W1 L H G K M S * P1 L H G K S) • lc (aC L H G K M S) v -
      (2 * Q1 L H G S * W1 L H G K M S) • lc (bC L H G K M S) v +
      (P1 L H G K S * Q1 L H G S) • lc (cC L H G K M S) v := by
  ext i
  simp [lc, wC, Finset.sum_apply, Fin.sum_univ_five]
  ring

/-- **Euler reduction.** If `x · a = −2(L+2) S q`, `x · b = −(3L+7) S p`, `x · c = −(4L+10) S w`,
then for `U = 2(L+2) q b − (3L+7) p a` and `W = w p a − 2 q w b + p q c`,
`S (U × W) + p q det(a, b, c) x = 0`. -/
theorem smul_cross_add (L S q p w : R) (x a b c : Fin 3 → R)
    (hxa : x ⬝ᵥ a = -(2 * (L + 2)) * S * q) (hxb : x ⬝ᵥ b = -(3 * L + 7) * S * p)
    (hxc : x ⬝ᵥ c = -(4 * L + 10) * S * w) :
    S • (((2 * (L + 2) * q) • b - ((3 * L + 7) * p) • a) ⨯₃
        ((w * p) • a - (2 * q * w) • b + (p * q) • c)) +
      (p * q * (a ⬝ᵥ b ⨯₃ c)) • x = 0 := by
  simp only [dotProduct, Fin.sum_univ_three] at hxa hxb hxc
  ext i
  fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three]
  · linear_combination (p * q * (b 1 * c 2 - b 2 * c 1)) * hxa +
      (p * q * (c 1 * a 2 - c 2 * a 1)) * hxb + (p * q * (a 1 * b 2 - a 2 * b 1)) * hxc
  · linear_combination (p * q * (b 2 * c 0 - b 0 * c 2)) * hxa +
      (p * q * (c 2 * a 0 - c 0 * a 2)) * hxb + (p * q * (a 2 * b 0 - a 0 * b 2)) * hxc
  · linear_combination (p * q * (b 0 * c 1 - b 1 * c 0)) * hxa +
      (p * q * (c 0 * a 1 - c 1 * a 0)) * hxb + (p * q * (a 0 * b 1 - a 1 * b 0)) * hxc

end PlasmaLean.Fields.NullCone
