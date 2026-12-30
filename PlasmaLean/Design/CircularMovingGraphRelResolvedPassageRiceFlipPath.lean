/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlipMonitor

/-! # Pointwise charge accounting through the held terminal and the live part of the bin -/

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

def patchInvoice (a b : I) (C Δ : ℝ) (f : Kinetic.Book → ℝ → ℝ) (z : Kinetic.Book) :=
  C*f z b + C*f z a + (C/Δ)*∫ t in Ioc (a:ℝ) b, f z t

theorem at_price (a : I) (h χ : Space → ℝ) (k : Local u₀ A₀ ℓ)
    (f : Phase → ℝ) (j : f = u₀.1 ∨ f = u₀.2.1) (b : |f (travel z t)| ≤ C) :
    |Bin.gap a χ h z (travel z t) * f (travel z t)| ≤
      C * patchGap a A₀ ℓ χ h z t := by
  unfold patchGap
  split
  · rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right b (abs_nonneg _)
  next v =>
    obtain ⟨q,e⟩ := k (travel z t) v
    have y : f (travel z t) = 0 := j.elim (by rintro rfl; exact q) (by rintro rfl; exact e)
    rw [y,mul_zero,abs_zero,mul_zero]

theorem charge_price (reg : Cuts.Regular D) (p : Process D Y i P)
    (m : MeasurableSet A₀) (k : Local u₀ A₀ ℓ) (ab : a₀ ≤ b₀) (e : u₀ ∈ tests Y i)
    (j : Measurable h) (c : ContDiff ℝ ∞ χ) (q : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (pd : 0 < Δ) (nc : 0 ≤ C)
    (w : ∀ᵐ z ∂P, Throughout z (fun x => |u₀.1 x| ≤ C ∧ |u₀.2.1 x| ≤ C/Δ)) :
    ∀ᵐ z ∂P, Bin.charge a₀ b₀ Y i χ h u₀ z ≤
      patchInvoice a₀ b₀ C Δ (patchGap a₀ A₀ ℓ χ h) z := by
  filter_upwards [w,Bin.held p,Bin.charge_eq reg p ab e h c q] with z b r a
  have g := watch_gap a₀ m ℓ c.continuous.measurable q j
  let f := patchGap a₀ A₀ ℓ χ h
  have y (t : I) := at_price a₀ h χ k u₀.1 (.inl rfl) (r.all b t t.property).1
  have v : |Kinetic.along (fun s => Bin.gap a₀ χ h z s * u₀.2.1 s) a₀ b₀ z| ≤
      (C/Δ)*∫ t in Ioc (a₀:ℝ) b₀, f z t := by
    have v₁ := g.path z a₀ b₀
    rw [← Real.norm_eq_abs,Kinetic.along,← integral_const_mul]
    refine le_trans ?_ (setIntegral_mono_set (v₁.const_mul (C/Δ))
      (ae_of_all _ fun t => mul_nonneg (div_nonneg nc pd.le) (g.bound z t).1)
      (Filter.Eventually.of_forall (fun t (h : t ∈ Ioc (a₀:ℝ) b₀ ∩ lived z) => h.1)))
    refine norm_integral_le_of_norm_le ((v₁.mono_set inter_subset_left).const_mul _) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.inter (show
      MeasurableSet (lived z) from measurableSet_Ioc))] with t h₁
    rw [Real.norm_eq_abs]
    exact at_price a₀ h χ k _ (.inr rfl) (b.2.2 t h₁.2).2
  rw [a]
  exact (le_abs_self _).trans ((abs_sub _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add (y b₀) (y a₀))) v))

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
