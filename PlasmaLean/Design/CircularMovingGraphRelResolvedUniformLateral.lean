/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedUniformPrefix

/-! # Isotropic light-cone estimates for varying angular laws -/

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

open LaunchCap Pulse RelJump
open Rel.Kernel.Local.Reaction
variable {τ β c e T P₀ R N Q L S C₀ : ℝ} {P : Parameters}
    {v : Device τ β} {p : 0 ≤ T} {s : Sensors} {d : 0 ≤ P.A+T*N}
    {rate : ℕ → Fin 6 → ℝ → ℝ}
    {h : ∀ n i, Measurable (rate n i)} {δ ε : ℕ → ℝ} {k : ℕ → MaxwellGroup.Kernel}
variable {Λ width : ℕ → ℝ} {pw : ∀ n, 0 < width n} {pΛ : ∀ n, 0 < Λ n} {f₀ : ℕ → Total}

open Pulse.Discrepancy.Exterior Pulse.Exterior Column
open Pulse.Discrepancy Pulse.Transport Pulse.Discrepancy.Comparison
open Average (Spacetime)
variable (r : ∀ n, Run v (pw n) (pΛ n) e T p P P₀ R N Q L
      s (f₀ n) (k n) (h n) (δ n))

open Pulse.Retarded

theorem Run.drifting_lateral {B₀ : ℝ} (bound : Run.Bounded r B₀) (pd : ∀ n, 0 < δ n)
    {S τ : ℝ} {center : ℕ → Space} {z : ℕ → ℕ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ}
    (w : Pulse.Frames (fun n => (r n).time) (fun n => (r n).f) S L center s F z)
    (short : τ ∈ Ico 0 S) (pos : 0 ≤ L)
    {X J : Set Space} (cp : IsCompact X) (mj : MeasurableSet J)
    (sub : ∀ x ∈ J, closedBall x τ ⊆ X)
    {Y : Pulse.Exterior.Profile} {Z : ℝ → Cell} (ref : ReferenceCell v.a s P τ L Y Z)
    (j : Fin 6)
    (bulk : Flat.Bulk τ L X (Flat.diff (fun n => (r n).time) F center z Y j))
    (η : ℝ) (pη : 0 < η) :
    ∀ᶠ n in atTop, ∀ᵐ y ∂volume.restrict (J ×ˢ Icc 0 τ),
      |Lateral.discrepancy (Uniform.cost L (Flat.diff (fun n => (r n).time) F center z Y j n)) y| ≤ η := by
  obtain ⟨_,v⟩ := Run.drifting_prefix r bound pd w strictMono_id short
  obtain ⟨B,u⟩ := (ref.compact j).exists_bound_of_continuous (ref.smooth j).continuous
  let d := Uniform.translated 0
  have cd : Continuous d.axial := by unfold Column.Sheet.Coordinates.axial; fun_prop
  obtain ⟨R,bv⟩ := cp.exists_bound_of_continuousOn cd.continuousOn
  have hz : ∀ x ∈ J, |d.axial x| + τ ≤ R+τ :=
    fun x hx => add_le_add (bv x (sub x hx (mem_closedBall_self short.1))) le_rfl
  have hm : Measurable (fun y : Uniform.Domain => Y j (y.1.1,y.2)) :=
    (ref.smooth j).continuous.measurable.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨χ,dc,kc,rad,eq⟩ := Uniform.exact_test (ref.smooth j) (ref.compact j) (ref.radial j) cp
  have le : zone τ X L ≤ Discrepancy.phase S L :=
    Measure.prod_mono (Measure.restrict_mono (show sectionSet τ X ⊆ Pulse.slab S from
      fun _ h => Ioo_subset_Ioo_right short.2.le h.1) le_rfl) le_rfl
  refine Uniform.uniform_radial d (f:=fun y => Y j (y.1.1,y.2))
    (Y:=fun n i => aligned (fun n => (r n).time) F center z i n)
    (h:=fun n => h (z n)) j pos short.1 dc kc rad eq cp mj sub hz hm
    (fun y => u (y.1.1,y.2)) (abs_nonneg (s.v.M+B)) (v X) (w.joint j) ?_ bulk.lim η pη
  intro n
  filter_upwards [ae_mono le (w.box j n)] with y hy
  exact (abs_sub ..).trans ((add_le_add ((abs_of_nonneg hy.1).trans_le hy.2)
    (u (y.1.fst,y.2))).trans (le_abs_self _))

theorem Run.drifting_high {B₀ : ℝ} (bound : Run.Bounded r B₀) (pd : ∀ n, 0 < δ n)
    {S τ : ℝ} {center : ℕ → Space} {z : ℕ → ℕ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ}
    (w : Pulse.Frames (fun n => (r n).time) (fun n => (r n).f) S L center s F z)
    (short : τ ∈ Ico 0 S) (pos : 0 ≤ L)
    {X J : Set Space} (cp : IsCompact X) (mj : MeasurableSet J)
    (sub : ∀ x ∈ J, closedBall x τ ⊆ X)
    {Y : Pulse.Exterior.Profile} {Z : ℝ → Cell} (ref : ReferenceCell v.a s P τ L Y Z)
    (j : Fin 6)
    (bulk : Flat.Bulk τ L X (Flat.diff (fun n => (r n).time) F center z Y j))
    {Pcut : ℝ}
    (off : ∀ᵐ x ∂Rays.region τ X, ∀ᵐ p ∂volume.restrict (closedBall (0:Space) L),
      Pcut < ‖p‖ → Y j (x.fst,p) = 0)
    (η : ℝ) (pη : 0 < η) :
    ∀ᶠ n in atTop, ∀ᵐ y ∂volume.restrict (J ×ˢ Icc 0 τ),
      (∫ w in ball y.1 y.2, ∫ p in closedBall (0:Space) L \ closedBall 0 Pcut,
        |aligned (fun n => (r n).time) F center z j n
          (WithLp.toLp 2 (y.2-‖w-y.1‖,w)) p|) ≤ η := by
  filter_upwards [Run.drifting_lateral r bound pd w short pos cp mj
    sub ref j bulk η pη] with n hn
  have d := Uniform.high_trace (H:=fun y => Y j (y.1.fst,y.2)) mj sub
    (w.joint j n) (bulk.meas n) (bulk.int n) off
  filter_upwards [d,hn] with y hy hy'
  exact hy.trans ((le_abs_self _).trans hy')

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
