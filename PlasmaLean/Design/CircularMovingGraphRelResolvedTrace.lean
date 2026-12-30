/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBulk
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyUniformFlatHigh

/-! # Control of high momenta on lateral light cones -/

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
    {rate : Fin 6 → ℝ → ℝ}
    {h : ∀ i, Measurable (rate i)} {δ ε : ℕ → ℝ} {k : ℕ → MaxwellGroup.Kernel}
variable {Λ width : ℕ → ℝ} {pw : ∀ n, 0 < width n} {pΛ : ∀ n, 0 < Λ n} {f₀ : ℕ → Total}

open Pulse.Discrepancy.Exterior Pulse.Exterior Column
open Pulse.Discrepancy Pulse.Transport Pulse.Discrepancy.Comparison
open Average (Spacetime)
variable (r : ∀ n, Run v (pw n) (pΛ n) e T p P P₀ R N Q L
      s (f₀ n) (k n) h (δ n))

open Pulse.Retarded

theorem Run.field_ceiling (b : LaunchCap.Bounds v.v v.H C₀)
    (pt : 0 < T) (pl : Q < L) (sg : Pulse.Sample.Singular L rate)
    (large : Tendsto Λ atTop atTop) (unit : ∀ n, (k n).UnitAt (ε n)) (pd : ∀ n, 0 < δ n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc 0 (r n).time, ∀ y : Space,
      ‖((k n).observe (extend (r n).pos.le (prefixHistory (r n).le (r n).u) t) y,
        (r n).D.val t y)‖ ≤ B := by
  obtain ⟨B,_,pb,_,_,lifetime⟩ := lifetime b pt pl h sg P N e
  refine ⟨B,pb,?_⟩
  filter_upwards [large.eventually lifetime] with n hn t ht y
  exact (observe_pair (k n) (r n).pos.le _ (r n).D (r n).pulse.evolution.field.real
    (b.background (unit n) (r n).background) t y).trans ((hn (unit n) (pd n) (r n)).2 t ht)

theorem Run.observed_prefix (b : LaunchCap.Bounds v.v v.H C₀)
    (pt : 0 < T) (pl : Q < L) (sg : Pulse.Sample.Singular L rate)
    (large : Tendsto Λ atTop atTop) (unit : ∀ n, (k n).UnitAt (ε n)) (pd : ∀ n, 0 < δ n)
    {S C t : ℝ} {center : ℕ → Space} {z ι : ℕ → ℕ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    (w : Pulse.Sample (fun n => (r n).time) (fun n => (r n).f) S L C center s P F z g)
    (mono : StrictMono ι) (short : t ∈ Ico 0 S) :
    ∃ D : ℝ, ∀ X : Set Space, ∀ᶠ n in atTop,
      Uniform.Observed (charges e) masses masses_pos h D t (P.loss+shift P) P.A N X
        (fun j => aligned (fun l => (r l).time) F center z j (ι n)) := by
  obtain ⟨B,_,u⟩ := Run.field_ceiling r b pt pl sg large unit pd
  refine ⟨(‖Pulse.Transport.electric‖+‖Pulse.Transport.magnetic‖)*B,fun X => ?_⟩
  filter_upwards [(w.mono.comp mono).tendsto_atTop.eventually (u.and (w.reach t short.2))]
    with n hn
  exact Uniform.observed_during (Y:=fun j => F j (z (ι n)))
    (r (z (ι n))).pulse (pd _) short.1 hn.2 (center _) hn.1 (fun j => w.represents j _)

theorem Run.flat_lateral (b : LaunchCap.Bounds v.v v.H C₀)
    (pt : 0 < T) (pl : Q < L) (sg : Pulse.Sample.Singular L rate)
    (large : Tendsto Λ atTop atTop) (unit : ∀ n, (k n).UnitAt (ε n)) (pd : ∀ n, 0 < δ n)
    {S C τ : ℝ} {center : ℕ → Space} {z : ℕ → ℕ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    (w : Pulse.Sample (fun n => (r n).time) (fun n => (r n).f) S L C center s P F z g)
    (short : τ ∈ Ico 0 S) (pos : 0 ≤ L)
    {X J : Set Space} (cp : IsCompact X) (mj : MeasurableSet J)
    (sub : ∀ x ∈ J, closedBall x τ ⊆ X)
    {Y : Pulse.Exterior.Profile} {Z : ℝ → Cell} (ref : ReferenceCell v.a s P τ L Y Z)
    (j : Fin 6)
    (bulk : Flat.Bulk τ L X (Flat.diff (fun n => (r n).time) F center z Y j))
    (η : ℝ) (pη : 0 < η) :
    ∀ᶠ n in atTop, ∀ᵐ y ∂volume.restrict (J ×ˢ Icc 0 τ),
      |Lateral.discrepancy (Uniform.cost L (Flat.diff (fun n => (r n).time) F center z Y j n)) y| ≤ η := by
  obtain ⟨_,v⟩ := Run.observed_prefix r b pt pl sg large unit pd w strictMono_id short
  obtain ⟨B,u⟩ := (ref.compact j).exists_bound_of_continuous (ref.smooth j).continuous
  let d := Uniform.translated 0
  have cd : Continuous d.axial := by unfold Column.Sheet.Coordinates.axial; fun_prop
  obtain ⟨R,bv⟩ := cp.exists_bound_of_continuousOn cd.continuousOn
  have hz : ∀ x ∈ J, |d.axial x| + τ ≤ R+τ :=
    fun x hx => add_le_add (bv x (sub x hx (mem_closedBall_self short.1))) le_rfl
  have hm : Measurable (fun y : Uniform.Domain => Y j (y.1.1,y.2)) :=
    (ref.smooth j).continuous.measurable.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact Uniform.aligned_trace d h sg w short.1 pos short.2.le cp mj sub hz hm
    (fun y => u (y.1.1,y.2)) (v X) j bulk η pη

theorem Run.flat_high (b : LaunchCap.Bounds v.v v.H C₀)
    (pt : 0 < T) (pl : Q < L) (sg : Pulse.Sample.Singular L rate)
    (large : Tendsto Λ atTop atTop) (unit : ∀ n, (k n).UnitAt (ε n)) (pd : ∀ n, 0 < δ n)
    {S C τ : ℝ} {center : ℕ → Space} {z : ℕ → ℕ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    (w : Pulse.Sample (fun n => (r n).time) (fun n => (r n).f) S L C center s P F z g)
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
  filter_upwards [Run.flat_lateral r b pt pl sg large unit pd w short pos cp mj
    sub ref j bulk η pη] with n hn
  have d := Uniform.high_trace (H:=fun y => Y j (y.1.fst,y.2)) mj sub
    (w.observations.joint j n) (bulk.meas n) (bulk.int n) off
  filter_upwards [d,hn] with y hy hy'
  exact hy.trans ((le_abs_self _).trans hy')

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
