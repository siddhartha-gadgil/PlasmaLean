/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlipMatch

/-! # A sharp end-and-drift charge paid by oriented changes of side -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Encounter
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
    {t Δ : ℝ}


open Resolved.Maximal
variable {r : Measurement d} {A₀ D₀ U : Set Space} {G : ℝ → Phase → ℝ}
  {a₀ b₀ : I} {s δ η C : ℝ} {χ h : Space → ℝ} {u₀ : Jet Phase}

def massAt (P : Measure Kinetic.Book) (A : Set Space) (σ a t : ℝ) :=
  ∫ z, switchSide A σ a t z ∂P

theorem watch_switch (o : IsOpen A) (σ a : ℝ) :
    Monitor (fun z t => switchSide A σ a t z) :=
  ⟨switch_meas o.measurableSet σ measurable_fst measurable_const measurable_snd,
    fun _ _ => switch_range ..⟩

theorem mass_same (A : Set Space) (σ a : ℝ) (P : Measure Kinetic.Book) :
    massAt P A σ a a = 0 := by
  simp [massAt,switchSide]

theorem sharp_price (j : d.Preserved y r.cells) (reg : Cuts.Regular D)
    (p : Process D r.system i P) (a : Cuts.Regular A) (o : IsOpen A)
    (k : Bornology.IsBounded A) (q : closure A ⊆ protectedSI v W w Λ) (u : |σ| = 1)
    (m : MeasurableSet A₀) (l : 0 < ℓ) (e : Aligned h A₀ A ℓ) (c : Continuous h)
    (a₀ : I) (ht : t ∈ I) (le : (a₀:ℝ) ≤ t) :
    (∫ z, patchGap a₀ A₀ ℓ (heightSign (atScale h ℓ)) (atScale h ℓ) z t ∂P) ≤
      2 * massAt P A σ a₀ t := by
  have := p.finite
  have w : Continuous (atScale h ℓ) := c.comp (continuous_const_smul ℓ⁻¹)
  refine le_trans ?_ (le_of_eq (mismatch_mean j reg p (a₀:=a₀) (b₀:=⟨t,ht⟩)
    le a o k q u))
  apply integral_mono_ae ((watch_sign a₀ m ℓ w).mean t)
    ((side_int o.measurableSet t).sub (side_int o.measurableSet a₀)).abs
  filter_upwards [Bin.held p,short p l,avoid a p a₀.property,avoid a p ht] with z b s₀ m w
  exact aligned_gap e b s₀ ht m w

def switchPrice (P : Measure Kinetic.Book) (A : Set Space) (σ a b Δ : ℝ) :=
  massAt P A σ a b + (1/Δ)*∫ t in Ioc a b, massAt P A σ a t

theorem bill_price (j : d.Preserved y r.cells) (reg : Cuts.Regular D)
    (p : Process D r.system i P) (a : Cuts.Regular A) (o : IsOpen A)
    (k : Bornology.IsBounded A) (q : closure A ⊆ protectedSI v W w Λ) (u : |σ| = 1)
    (m : MeasurableSet A₀) (l : 0 < ℓ) (e : Aligned h A₀ A ℓ) (c : Continuous h)
    (ab : a₀ ≤ b₀) (pd : 0 < Δ) (nc : 0 ≤ C) :
    billAt P a₀ b₀ C Δ (patchGap a₀ A₀ ℓ (heightSign (atScale h ℓ)) (atScale h ℓ)) ≤
      2*C * switchPrice P A σ a₀ b₀ Δ := by
  have := p.finite
  have b := sharp_price j reg p a o k q u m l e c a₀ b₀.property ab
  have f := sharp_price j reg p a o k q u m l e c a₀ a₀.property le_rfl
  have w : Continuous (atScale h ℓ) := c.comp (continuous_const_smul ℓ⁻¹)
  have y₁ := (watch_sign a₀ m ℓ w).both (P:=P) a₀ b₀
  have y₂ := (watch_switch o σ a₀).both (P:=P) a₀ b₀
  have y₃ := integral_mono_ae y₁.integral_prod_right (y₂.integral_prod_right.const_mul 2)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
      sharp_price j reg p a o k q u m l e c a₀ (Bin.between (Ioc_subset_Icc_self ht)) ht.1.le)
  rw [integral_const_mul] at y₃
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b nc)
    (mul_le_mul_of_nonneg_left f nc)) (mul_le_mul_of_nonneg_left y₃
      (div_nonneg nc pd.le))).trans_eq ?_
  rw [mass_same,switchPrice]
  simp only [massAt,Function.uncurry]
  ring

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
