/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelLedgerRate


/-! # Physical ledger for the complete ten-second interval -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal Interval

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {r : Rates} (s : Stocks r)

/-- The surviving fuels, transferred slow helium, and the electrons.
This is laboratory kinetic energy, before velocity corrections. -/
def thermalStock (fuel e : ℝ → ℝ) (t : ℝ) :=
  fuel t + 22.5 * (s.burn t - s.fast t) + e t

/-- Account for emitted neutrons without assigning electrical credit. -/
def chargedAndNeutrons (fuel e N : ℝ → ℝ) (t : ℝ) :=
  thermalStock s fuel e t + s.energy t + ∫ y in (0:ℝ)..t, N y

/-- Local rates and prefix identities per initial electron. -/
structure Book (fuel e N L B C : ℝ → ℝ) : Prop where
  neutron : ∀ t ∈ Icc 0 10, N t = Q*r.rate t + L t - r.power t
  fuel_loss : ∀ t ∈ Icc 0 10, HasDerivWithinAt fuel (-L t) (Icc 0 10) t
  thermal : ∀ t ∈ Icc 0 10, HasDerivWithinAt (thermalStock s fuel e)
    (3*s.energy t - L t - B t - C t) (Icc 0 10) t
  total : ∀ t ∈ Icc 0 10, HasDerivWithinAt (chargedAndNeutrons s fuel e N)
    (Q*r.rate t - B t - C t) (Icc 0 10) t
  physical : ∀ t ∈ Icc 0 10, chargedAndNeutrons s fuel e N t =
    thermalStock s fuel e 0 + Q*s.burn t - (∫ y in (0:ℝ)..t, B y) - (∫ y in (0:ℝ)..t, C y)
  split : ∀ t ∈ Icc 0 10, chargedAndNeutrons s fuel e N t =
    thermalStock s fuel e 0 + 17589*s.burn t + (Q-17589)*s.burn t -
      (∫ y in (0:ℝ)..t, B y) - (∫ y in (0:ℝ)..t, C y)

variable {fuel e N L B C : ℝ → ℝ}

theorem book_of_rates
    (loss : ∀ t ∈ Icc 0 10, HasDerivWithinAt fuel (-L t) (Icc 0 10) t)
    (n : ∀ t ∈ Icc 0 10, N t = Q*r.rate t + L t - r.power t)
    (cL : ContinuousOn L (Icc 0 10))
    (electron : ∀ t ∈ Icc 0 10,
      HasDerivWithinAt e (3*s.energy t - 22.5*(3*s.fast t) - B t - C t) (Icc 0 10) t)
    (iB : IntervalIntegrable B volume 0 10) (iC : IntervalIntegrable C volume 0 10) :
    Book s fuel e N L B C := by
  have cN : ContinuousOn N (Icc 0 10) :=
    (((continuousOn_const.mul r.cR).add cL).sub r.cY).congr n
  have th (t) (h : t ∈ Icc (0:ℝ) 10) : HasDerivWithinAt (thermalStock s fuel e)
      (3*s.energy t - L t - B t - C t) (Icc 0 10) t := by
    have a := (((s.db t h).sub (s.df t h)).const_mul 22.5).hasDerivWithinAt
      (s := Icc (0:ℝ) 10)
    convert ((loss t h).add a).add (electron t h) using 1
    · rfl
    ring
  have tt (t) (h : t ∈ Icc (0:ℝ) 10) : HasDerivWithinAt (chargedAndNeutrons s fuel e N)
      (Q*r.rate t - B t - C t) (Icc 0 10) t := by
    convert ((th t h).add (s.de t h).hasDerivWithinAt).add
      (Depletion.prefix_deriv cN h) using 1
    · rfl
    rw [n t h]
    ring
  refine ⟨n,loss,th,tt,?_,?_⟩
  all_goals
    intro t ht
    have sub : Icc 0 t ⊆ Icc (0:ℝ) 10 := Icc_subset_Icc_right ht.2
    have j : [[(0:ℝ),t]] ⊆ [[(0:ℝ),10]] := by
      rw [uIcc_of_le ht.1,uIcc_of_le (by norm_num : (0:ℝ) ≤ 10)]
      exact sub
    have iR : IntervalIntegrable r.rate volume 0 t := (r.cR.mono sub).intervalIntegrable_of_Icc ht.1
    have q := iR.const_mul Q
    have h := iB.mono_set j
    have g := iC.mono_set j
    have w := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (f := chargedAndNeutrons s fuel e N) (f' := fun x => Q*r.rate x - B x - C x)
      (fun x hx => (tt x (sub hx)).continuousWithinAt.mono sub)
      (fun x hx => (tt x (sub (Ioo_subset_Icc_self hx))).hasDerivAt
        (Icc_mem_nhds hx.1 (hx.2.trans_le ht.2))) ((q.sub h).sub g)
    have z : chargedAndNeutrons s fuel e N 0 = thermalStock s fuel e 0 := by
      simp [chargedAndNeutrons,s.ze]
    rw [z,intervalIntegral.integral_sub (q.sub h) g,intervalIntegral.integral_sub q h,
      intervalIntegral.integral_const_mul,← s.events ht] at w
    linarith only [w]

end Kernel
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
