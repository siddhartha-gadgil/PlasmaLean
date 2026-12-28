/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockCover

/-! # Monotonicity of integrated causal probes on an observation window -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Clock
open scoped Interval
open Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}


def value (D : Set Space) (f : ℝ × Space → ℝ) (ρ : ℝ → Space → ℝ) (t : ℝ) :=
  ∫ x in D, f (t,x)*ρ t x

def Pays (D : Set Space) (ρ S : ℝ → Space → ℝ) (f : ℝ × Space → ℝ) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, a ≤ b →
    value D f ρ a + (∫ t in a..b, value D f S t) ≤ value D f ρ b

variable {f : ℝ × Space → ℝ}

theorem Window.smooth (w : Window D W A J) (h : Channel W M ρ S J)
    (c : ContDiff ℝ ∞ f) (m : Growing f) (u : ∀ z, 0 ≤ f z) :
    Pays D ρ S f := by
  intro a ha b hb hab
  obtain ⟨B,d,k,p,q,one⟩ := cover w.reg ha hb
  let g (z) := k z * f z
  have l := survive d (subset_univ _) (w.global h) (times_probe p c m u q) ha hb hab
  have e (G : ℝ → Space → ℝ) (t : ℝ) (ht : t ∈ Icc a b) :
      Gross.Cone.tested g (masked D G) t = value D f G t := by
    rw [Gross.Cone.tested,mask_test w.reg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem w.reg.op.measurableSet] with x hx
    rw [Gross.Cone.slice,show g (t,x) = k (t,x)*f (t,x) from rfl,one t ht x hx,one_mul]
  rw [← e ρ a (left_mem_Icc.mpr hab),← e ρ b (right_mem_Icc.mpr hab),
    ← intervalIntegral.integral_congr (f:=Gross.Cone.tested g (masked D S)) (g:=value D f S)
      (fun t ht => e S t (by rwa [uIcc_of_le hab] at ht))]
  exact l

theorem Window.total (w : Window D W A J) (h : Channel W M ρ S J)
    (ha : a ∈ I) (hb : b ∈ I) :
    Cuts.mass D ρ b - Cuts.mass D ρ a = ∫ t in a..b, Cuts.mass D S t := by
  obtain ⟨g,c,_,one,k,s⟩ := w.reg.bd.isCompact_closure.exists_contDiff_cutoff_eventuallyEq_one
    isOpen_univ (subset_univ _)
  have e (G : ℝ → Space → ℝ) (t) : testMass g (masked D G) t = Cuts.mass D G t := by
    rw [mask_test w.reg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem w.reg.op.measurableSet] with x hx
    rw [(one x (subset_closure hx)).self_of_nhds,one_mul]
  have l := ((w.global h).weak g c k s).2 _ ha _ hb
  have z : (∫ t in a..b, testFlux g J t) = 0 := by
    refine (intervalIntegral.integral_congr (g:=fun _ => 0) ?_).trans (by simp)
    intro t ht
    apply integral_eq_zero_of_ae
    filter_upwards [w.off _ (uIcc_subset_Icc ha hb ht)] with x hx
    by_cases j : x ∈ A
    · have a : g =ᶠ[𝓝 x] fun _ => 1 := one x (subset_closure (w.interior j))
      simp [a.fderiv_eq]
    rw [hx j,map_zero]
    rfl
  simp only [z,e,add_zero] at l
  exact l

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
