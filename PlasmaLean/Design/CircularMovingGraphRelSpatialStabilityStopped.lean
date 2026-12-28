/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityNeutral

/-! # Uniform smoothed pulses from neutral relative data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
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


/-- The sensors and both common bounds precede the choice of new neutral
initial data. The same data are used at every smoothing scale. -/
theorem ControlledBurn.neutral_stopped (h : ControlledBurn x y v H e T p) (pt : 0 < T) :
    ∃ (P : Parameters) (P₀ R N Q : ℝ), Mild.Column.Shared x y P.A P₀ ∧
      P.c = c ∧ P.q = 0.01 ∧ 0 < P.A ∧ 0 < P₀ ∧ 0 < R ∧ 0 ≤ N ∧ P₀ ≤ Q ∧
      ∃ d : 0 ≤ P.A+T*N, ∀ L > Q, ∀ F ≥ L, ∀ hi : Rel.Collision.A + 7000 ≤ F,
      let s := Sensors.radial (P.A+T*N) d F hi
      ∀ Λ, 0 < Λ → ∃ w u₀, Initialized v H x y e 1 P.A P₀ R Λ w u₀ ∧
      ∀ {ε : ℝ} {w' : Total}, ε ≤ 1 → Stability.Neutral (charges e) ε w w' →
      ∀ {rate : Fin 6 → ℝ → ℝ} (h : ∀ i, Measurable (rate i)),
      ∀ k : MaxwellGroup.Kernel, ∀ δ > 0,
      ∃ r : StoppedRun v H x y e T p P P₀ R N Q L s Λ k h δ ε, r.w = w' := by
  obtain ⟨B,J,R,_,_,_,_,m,_,r,_,_,_,f⟩ := h.common
  obtain ⟨M,J₀,columns⟩ := Mild.Column.shared x y
  obtain ⟨P,P₀,_,N,Q,mp,jp,hc,hq,hp,h0,_,hn,hQ,d,sources⟩ :=
    h.enlarge (max (2*B.A) M) (max J J₀)
  have big : 2*B.A ≤ P.A := (le_max_left _ _).trans mp
  have hj : J ≤ P₀ := (le_max_left _ _).trans jp
  refine ⟨P,P₀,R,N,Q,columns.enlarge ((le_max_right _ _).trans mp)
    ((le_max_right _ _).trans jp),hc,hq,hp,h0,r,hn,hQ,d,?_⟩
  intro L pl F fl hi s Λ pΛ
  obtain ⟨w,u₀,init,kernels⟩ := f Λ pΛ
  have nom := init.enlarge (show B.A ≤ P.A by linarith) hj
  refine ⟨w,u₀,nom,?_⟩
  intro ε w' de b rate hr k δ pd
  obtain ⟨D,bg,_⟩ := kernels k
  obtain ⟨z,_⟩ := sources F hi
  have st := b.start init.1.1 de
  have ready : Prepared e P.A P₀ (Λ*R) w' u₀ :=
    ⟨{ enlarge_start st hj with box := st.box.mono big },init.1.2⟩
  obtain ⟨u,g,full⟩ := z.pulse hr masses masses_pos k p D pd
    (enlarge_start ready.1 hQ) ready.2.1 ready.2.2
  have law := s.follows_of_pulse a.p P hn le_rfl full
  obtain ⟨S,ps,le,run,stop,support⟩ := full.stop pt pl
  have follow : s.follows a.p P (z.prefix le) hr δ g :=
    fun t ht => law t (Icc_subset_Icc_right le ht)
  have cap : ∀ t ∈ Icc 0 S, P.A+t*N ≤ s.v.M :=
    fun _ ht => add_le_add_right (mul_le_mul_of_nonneg_right (ht.2.trans le) hn) _
  exact ⟨⟨w',u₀,w,nom,ready,b.near,D,bg,z,u,g,full,S,ps,le,run,stop,support,follow,
    run.uncut_stop s a.p P stop follow cap rfl (Rel.Transfer.Window.outer_plateau _ d F) fl⟩,rfl⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
