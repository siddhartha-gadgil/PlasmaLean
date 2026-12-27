/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelStationaryFuel

/-! # Full reaction source for the emitted product momenta -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

/-- From the weak production balance to the prefix equation, including
the inventory loss at its prescribed transfer rate. -/
theorem Emitter.Weak.prefix {b : ℝ} {birth inventory : ℝ → Measure Space}
    (e : Emitter.Weak b birth inventory)
    {f : Space → ℝ} (mf : Measurable f) {C : ℝ} (bf : ∀ p, ‖f p‖ ≤ C) :
    PrefixEquation (fun t => ∫ p, f p ∂inventory t)
      (fun t => (∫ p, f p ∂birth t) - b * ∫ p, f p ∂inventory t) := by
  obtain ⟨i,j,h⟩ := e.2.2 f mf ⟨C,bf⟩
  refine ⟨j,i.continuousOn.sub (continuousOn_const.mul j),?_⟩
  intro t ht
  have z := h 0 (by norm_num)
  rw [intervalIntegral.integral_same] at z
  dsimp only at z
  rw [z,zero_add]
  exact h t ht

namespace Zone

variable {a : Preparation} {c N : ℝ} (z : Zone a c N)

/-- Isotropic direction in the centre of momentum followed by the full
relativistic boost to laboratory momentum, averaged at this collision rate. -/
def birthTest (out : Draw → Space) (f : Space → ℝ) :=
  z.eventTest (fun x => ∫ dir, f (out (x,dir)) ∂isotropic)

/-- Product balance on the original momentum test. Bounded extension is
needed only within the proof of the identity for the finite source measures. -/
theorem product_equation {out : Draw → Space} {b m : ℝ}
    {Y : ℝ → Measure Space} (mo : Measurable out)
    (e : Emitter.Weak b (emits a.ht c (0.01*N) z.u z.v out) Y)
    (rot : ∀ t ∈ Icc (0:ℝ) 10, RotationLaw (Y t) m)
    (bound : ∀ y, kernel c a.θ y.1 ≠ 0 → ‖out y‖ < momentumCap) :
    SpeciesEquation Y m
      (fun f t => z.birthTest out f t - b * ∫ p, f p ∂Y t) := by
  refine ⟨rot,?_⟩
  intro f cf
  obtain ⟨F,C,mF,bF,eF⟩ := bounded_extension cf
  have same (t : ℝ) (h : t ∈ Icc (0:ℝ) 10) :
      (∫ p, f p ∂Y t) = ∫ p, F p ∂Y t :=
    integral_congr_ae ((rot t h).supp.mono fun _ hp => (eF _ hp).symm)
  refine (e.prefix mF bF).congr (fun t h => same t h) ?_
  intro t h
  dsimp only
  rw [same t h]
  congr 1
  symm
  unfold birthTest eventTest
  refine emission z.d mo mF ((norm_nonneg _).trans (bF 0))
    (fun y _ => bF (out y)) ?_ h
  intro x nz
  exact integral_congr_ae (ae_of_all _ fun dir => eF _ (bound (x,dir) nz))

/-- Fast helium has one boosted product per event, followed by transfer
to the slow inventory at the prescribed rate of three per second. -/
def fastSource (f : Space → ℝ) (t : ℝ) :=
  z.birthTest (Function.uncurry (outAlpha a.θ)) f t - 3 * ∫ p, f p ∂z.helium t

/-- Uncharged neutron inventory with the corresponding boosted momentum. -/
def neutralSource (f : Space → ℝ) := z.birthTest (Function.uncurry (outNeutron a.θ)) f

/-- Fast helium production and loss on the shared trajectory. -/
theorem fast_equation : SpeciesEquation z.helium Collision.A z.fastSource := by
  refine z.product_equation (outAlpha_measurable a.θ) (populations z.d).1
    (fun _ h => (z.product_rotation h).1) ?_
  intro y nz
  have pt : 0 < a.θ := by linarith only [a.ht.1]
  have cap : Collision.A + 6100 < momentumCap := by
    unfold momentumCap
    linarith only [Collision.masses.2.2.2.1.2]
  refine lt_of_le_of_lt ((shell_bounds Collision.positive.2.2.1 _).1.trans
    (add_le_add_right ?_ _)) cap
  exact (alphaU_bounds pt nz (v := y.2) (by simp)).1.2.le

/-- Neutron production on the same events and angles as the charged product. -/
theorem neutron_equation : SpeciesEquation z.neutral Collision.N z.neutralSource := by
  have e := z.product_equation (outNeutron_measurable a.θ) (populations z.d).2
    (fun _ h => (z.product_rotation h).2)
  have b (y : Draw) (nz : kernel c a.θ y.1 ≠ 0) :
      ‖Function.uncurry (outNeutron a.θ) y‖ < momentumCap := by
    have pt : 0 < a.θ := by linarith only [a.ht.1]
    have cap : Collision.N + 16290 < momentumCap := by
      unfold momentumCap
      linarith only [Collision.masses.2.2.2.2.2]
    refine lt_of_le_of_lt ((shell_bounds Collision.positive.2.2.2 _).1.trans
      (add_le_add_right ?_ _)) cap
    obtain ⟨i,act,h,_,_⟩ := alpha_birth pt nz
    have eq : Collision.labFrame (momenta a.θ y.1) = i.frame := by
      rw [h]
      exact Collision.Frame.eq_of_lab _ _ rfl i.lab_eq.symm
    change neutronEnergy a.θ y.1 y.2 ≤ 16290
    rw [neutronEnergy,eq]
    exact (i.neutron_window act («ω» := y.2) (by simp)).2.le
  have result := e b
  simp only [zero_mul,sub_zero] at result
  exact result

end Zone

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
