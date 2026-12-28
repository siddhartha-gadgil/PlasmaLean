/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakCommonLaunch

/-! # Fixed launch radius before the zone, kinetic cutoff and observer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift growth reach)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


open Pulse
variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₀ C₁ : ℝ}


namespace Stability.Peak


open Rel.Kernel.Local.Reaction (commonParameters)

theorem all_stopped
    (h : ControlledBurn x y v H e 10 (by norm_num)) :
    ∃ R > 0, ∀ {c : ℝ} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
      {P : Parameters} {P₀ N Q : ℝ} (q : Preset x y P P₀ N Q), ∀ L > Q, ∀ F ≥ L, ∀ hi : Rel.Collision.A + 7000 ≤ F,
      let s := Sensors.radial (P.A+10*N) q.radial F hi
      ∀ Λ, 0 < Λ → ∃ w u₀, Initialized v H x y e 1 P.A P₀ R Λ w u₀ ∧
      ∀ {ε : ℝ} {w' : Total}, ε ≤ 1 → Stability.Neutral (charges e) ε w w' →
      ∀ {rate : Fin 6 → ℝ → ℝ} (h : ∀ i, Measurable (rate i)),
      ∀ k : MaxwellGroup.Kernel, ∀ δ > 0,
      ∃ r : StoppedRun v H x y e 10 (by norm_num) P P₀ R N Q L s Λ k h δ ε, r.w = w' := by
  obtain ⟨_,_,R,_,_,_,_,_,_,r,_,_,_,f⟩ := h.common
  refine ⟨R,r,?_⟩
  intro c' x' y' P P₀ N Q q L pl F fl hi s Λ pΛ
  obtain ⟨w,u₀,init,kernels⟩ := f Λ pΛ
  have init := relabel init x' y'
  have nom := rebox init q.shared
  refine ⟨w,u₀,nom,?_⟩
  intro ε w' de b rate hr k δ pd
  obtain ⟨D,bg,_⟩ := kernels k
  obtain ⟨z⟩ := q.sources e F hi q.radial
  have st := b.start (rebox init q.half).1.1 de
  have ready : Prepared e P.A P₀ (Λ*R) w' u₀ :=
    ⟨{ st with box := st.box.mono (by linarith) },init.1.2⟩
  obtain ⟨u,g,full⟩ := z.pulse hr masses masses_pos k (by norm_num) D pd
    (enlarge_start ready.1 q.hQ) ready.2.1 ready.2.2
  have law := s.follows_of_pulse a.p P q.hn le_rfl full
  obtain ⟨S,ps,le,run,stop,support⟩ := full.stop (by norm_num) pl
  have follow : s.follows a.p P (z.prefix le) hr δ g :=
    fun t ht => law t (Icc_subset_Icc_right le ht)
  have cap : ∀ t ∈ Icc 0 S, P.A+t*N ≤ s.v.M :=
    fun _ ht => add_le_add_right (mul_le_mul_of_nonneg_right (ht.2.trans le) q.hn) _
  exact ⟨⟨w',u₀,w,nom,ready,b.near,D,bg,z,u,g,full,S,ps,le,run,stop,support,follow,
    run.uncut_stop s a.p P stop follow cap rfl (Rel.Transfer.Window.outer_plateau _ q.radial F) fl⟩,rfl⟩

end Stability.Peak
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
