/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinRoom

/-! # Position differences alone recover microscopic velocities from a time slice -/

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

namespace Gross.Splice
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join
open Cuts.PhaseMoment

open scoped ProbabilityTheory
variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {a : ∀ v : S, Segments D y i (g v) v δ}
variable {P : Measure (Route S)} {u : Piece S} {H : Route S}
variable {p : ℝ × Route S} {n : ℕ}
variable {f : Frame → Route S}

def chord (H : Route S) (s r : ℝ) := (r-s)⁻¹ • (trace H r - trace H s)

theorem norm_chord {s r : ℝ} (b : s < r) {m : Mark}
    (k : ‖(trace H r - trace H s) - (r-s) • transportVelocity m‖ ≤ 2*δ*(r-s)) :
    ‖chord H s r - transportVelocity m‖ ≤ 2*δ := by
  have e := sub_pos.mpr b
  have j : chord H s r - transportVelocity m =
      (r-s)⁻¹ • ((trace H r - trace H s) - (r-s) • transportVelocity m) := by
    rw [smul_sub,inv_smul_smul₀ e.ne']
    rfl
  rw [j,norm_smul,Real.norm_of_nonneg (inv_pos.mpr e).le,inv_mul_le_iff₀ e,mul_comm]
  exact k

/-- All secants within this radius use positions on the active trajectory. -/
def Chords (δ t ε : ℝ) (H : Route S) (m : Mark) :=
  ∀ s ∈ I, |s-t| ≤ ε → ∀ r ∈ I, |r-t| ≤ ε → s < r →
    s ∈ Icc (first H) (last H) ∧ r ∈ Icc (first H) (last H) ∧
      ‖chord H s r - transportVelocity m‖ ≤ 2*δ

theorem Draws.chords (u : Draws h a P t f) :
    ∀ᵐ z ∂frame D y i h t, 0 < radius t (f z) ∧
      ∀ ε ≤ radius t (f z), Chords δ t ε (f z) z.1.2 := by
  have b := u.histories.sector t
  rw [← u.draw] at b
  have e : ∀ᵐ H ∂liveAt P t, Valid D y i δ g H ∧ RegularAt H t :=
    ae_restrict_of_ae ((u.histories.causal.mono fun _ j => j.1).and (u.histories.regularAt t))
  rw [← u.living] at e
  filter_upwards [ae_of_ae_map u.joint.aemeasurable e,u.local,
    ae_of_ae_map (u.joint.prodMk measurable_fst.snd).aemeasurable b] with z q j w
  obtain ⟨n,l⟩ := q.1.select j.present
  change ‖transportVelocity z.1.2 - (label (t,f z) : Space)‖ ≤ δ at w
  rw [label,q.1.index_eq q.2.free l] at w
  refine ⟨q.1.positive_radius q.2 l,?_⟩
  intro ε k s hs cs r hr cr v
  have i := q.1.within q.2 l hs (cs.trans k)
  have o := q.1.within q.2 l hr (cr.trans k)
  exact ⟨q.1.when_active i,q.1.when_active o,norm_chord v (q.1.velocity_interval w i o v.le)⟩

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
