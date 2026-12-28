/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnLaunchCommon
public import PlasmaLean.Design.CircularMovingGraphRelColumnInterfaces
public import PlasmaLean.Design.CircularMovingGraphRelCapStopControlled

/-! # Shared launch and stopping parameters for the winding and both planar interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift growth reach)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species
open scoped NNReal RealInnerProductSpace ContDiff

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L M₀ J₀ : ℝ} {p : 0 ≤ T} {P : Parameters}

/-- The two budgets still precede the choice of any dilation or kernel.
The corresponding particle state and incident field can be held fixed for
every measurement radius. -/
theorem AmpleBurn.common (h : AmpleBurn x y v H e T p M₀ J₀) :
    ∃ (P : Parameters) (P₀ R N Q : ℝ), M₀ ≤ P.A ∧ J₀ ≤ P₀ ∧
      P.c = c ∧ P.q = 0.01 ∧ 0 < P.A ∧ 0 < P₀ ∧ 0 < R ∧ 0 ≤ N ∧ P₀ ≤ Q ∧
      ∃ d : 0 ≤ P.A+T*N, ∀ Λ, 0 < Λ →
      ∃ w u₀, Initialized v H x y e 1 P.A P₀ R Λ w u₀ ∧
      ∀ k : MaxwellGroup.Kernel, ∃ D : Flight.Field,
        (∀ t x, D.val t x = ∫ y, k.f (x-y) • (H ∘ Dilation.back Λ) y) ∧
      ∀ F, ∀ g : Rel.Collision.A + 7000 ≤ F,
      let s := Sensors.radial (P.A+T*N) d F g
      ∃ z : Mild.Source (charges e) T (P.loss+shift P) P.A N Q
        (combined P (s.theta a.p) (s.gain a.p P)),
        Measured s a.p P z p k D (Λ*R) w u₀ := by
  obtain ⟨P,P₀,R,N,Q,m,j,hc,hq,hp,h0,hr,hn,hQ,d,r⟩ := h
  refine ⟨P,P₀,R,N,Q,m,j,hc,hq,hp,h0,hr,hn,hQ,d,?_⟩
  intro Λ pΛ
  obtain ⟨_,y₀⟩ := r _ le_rfl
  obtain ⟨w,u₀,i,kernels⟩ := y₀ Λ pΛ
  refine ⟨w,u₀,i,?_⟩
  intro k
  obtain ⟨D,bg,_⟩ := kernels k
  refine ⟨D,bg,?_⟩
  intro F g s
  obtain ⟨z,_⟩ := r F g
  refine ⟨z,?_⟩
  intro rate h δ pd
  obtain ⟨u,t,burn⟩ := z.pulse h masses masses_pos k p D pd
    (enlarge_start i.1.1 hQ) i.1.2.1 i.1.2.2
  exact ⟨u,t,burn,s.follows_of_pulse a.p P hn le_rfl burn⟩

theorem AmpleBurn.stopped (b : AmpleBurn x y v H e T p M₀ J₀) (pt : 0 < T) :
    ∃ (P : Parameters) (P₀ R N Q : ℝ), M₀ ≤ P.A ∧ J₀ ≤ P₀ ∧
      P.c = c ∧ P.q = 0.01 ∧ 0 < P.A ∧ 0 < P₀ ∧ 0 < R ∧ 0 ≤ N ∧ P₀ ≤ Q ∧
      ∃ d : 0 ≤ P.A+T*N, ∀ L > Q, ∀ F ≥ L, ∀ hi : Rel.Collision.A + 7000 ≤ F,
      let s := Sensors.radial (P.A+T*N) d F hi
      ∀ (Λ : ℕ → ℝ), (∀ n, 0 < Λ n) → ∀ (k : ℕ → MaxwellGroup.Kernel),
      ∀ (rate : Fin 6 → ℝ → ℝ) (h : ∀ i, Measurable (rate i)) (δ : ℕ → ℝ),
        (∀ n, 0 < δ n) →
        Nonempty (∀ n, StoppedRun v H x y e T p P P₀ R N Q L s (Λ n) (k n) h (δ n)) := by
  obtain ⟨P,P₀,R,N,Q,m,j,hc,hq,hp,h0,hr,hn,hQ,d,r⟩ := b.common
  refine ⟨P,P₀,R,N,Q,m,j,hc,hq,hp,h0,hr,hn,hQ,d,?_⟩
  intro L pl F fl hi s Λ pΛ k rate h δ pd
  apply Classical.nonempty_pi.mpr
  intro n
  obtain ⟨w,u₀,init,e₁⟩ := r (Λ n) (pΛ n)
  obtain ⟨D,bg,e₂⟩ := e₁ (k n)
  obtain ⟨z,meas⟩ := e₂ F hi
  obtain ⟨u,f,full,law⟩ := meas rate h (δ n) (pd n)
  obtain ⟨S,ps,le,run,stop,support⟩ := full.stop pt pl
  have follow : s.follows a.p P (z.prefix le) h (δ n) f :=
    fun t ht => law t (Icc_subset_Icc_right le ht)
  have cap : ∀ t ∈ Icc 0 S, P.A+t*N ≤ s.v.M :=
    fun _ ht => add_le_add_right (mul_le_mul_of_nonneg_right (ht.2.trans le) hn) _
  exact ⟨⟨w,u₀,w,init,init.1,Perturb.Near.refl _ _ le_rfl,D,bg,z,u,f,full,S,ps,le,run,stop,support,follow,
    run.uncut_stop s a.p P stop follow cap rfl (Rel.Transfer.Window.outer_plateau _ d F) fl⟩⟩

/-- The same launch bounds cover both evolving radial populations and
the three-dimensional winding before any stopping threshold is chosen. -/
theorem ControlledBurn.shared_stopped (b : ControlledBurn x y v H e T p) (pt : 0 < T) :
    ∃ (P : Parameters) (P₀ R N Q : ℝ), Mild.Column.Shared x y P.A P₀ ∧
      P.c = c ∧ P.q = 0.01 ∧ 0 < P.A ∧ 0 < P₀ ∧ 0 < R ∧ 0 ≤ N ∧ P₀ ≤ Q ∧
      ∃ d : 0 ≤ P.A+T*N, ∀ L > Q, ∀ F ≥ L, ∀ hi : Rel.Collision.A + 7000 ≤ F,
      let s := Sensors.radial (P.A+T*N) d F hi
      ∀ (Λ : ℕ → ℝ), (∀ n, 0 < Λ n) → ∀ (k : ℕ → MaxwellGroup.Kernel),
      ∀ (rate : Fin 6 → ℝ → ℝ) (h : ∀ i, Measurable (rate i)) (δ : ℕ → ℝ),
        (∀ n, 0 < δ n) →
        Nonempty (∀ n, StoppedRun v H x y e T p P P₀ R N Q L s (Λ n) (k n) h (δ n)) := by
  obtain ⟨M,J,j⟩ := Mild.Column.shared x y
  obtain ⟨P,P₀,R,N,Q,m,w,h⟩ := (b.enlarge M J).stopped pt
  exact ⟨P,P₀,R,N,Q,j.enlarge m w,h⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
