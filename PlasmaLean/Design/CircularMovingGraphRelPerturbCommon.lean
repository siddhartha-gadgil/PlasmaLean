/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnLaunchCommon
public import PlasmaLean.Design.CircularMovingGraphRelColumnInterfaces
public import PlasmaLean.Design.CircularMovingGraphRelPerturbLaunch

/-! # One controlled source for all angular perturbations of the winding -/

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

/-- Common reference and perturbed launches. The phase ceiling is enlarged once,
before the measurement window, the dilation, the Maxwell kernel and the
angular perturbation. Both radial comparisons use this ceiling too. The
regularized source is independent of the perturbation and scattering law. -/
theorem ControlledBurn.perturbed (h : ControlledBurn x y v H e T p) :
    ∃ (P : Parameters) (P₀ R N Q : ℝ), Mild.Column.Shared x y P.A P₀ ∧
      P.c = c ∧ P.q = 0.01 ∧ 0 < P.A ∧ 0 < P₀ ∧ 0 < R ∧ 0 ≤ N ∧ P₀ ≤ Q ∧
      ∃ d : 0 ≤ P.A+T*N, ∀ Λ, 0 < Λ →
      ∃ w u₀, Initialized v H x y e 1 P.A P₀ R Λ w u₀ ∧
      (∀ {U : Set Space} {ε : ℝ} (b : Perturb.Profile U ε) (d : ε ≤ 1),
        Prepared e P.A P₀ (Λ*R) (b.modulate d w) u₀) ∧
      ∀ k : MaxwellGroup.Kernel, ∃ D : Flight.Field,
        (∀ t x, D.val t x = ∫ y, k.f (x-y) • (H ∘ Dilation.back Λ) y) ∧
      ∀ F, ∀ g : Rel.Collision.A + 7000 ≤ F,
      let s := Sensors.radial (P.A+T*N) d F g
      ∃ z : Mild.Source (charges e) T (P.loss+shift P) P.A N Q
        (combined P (s.theta a.p) (s.gain a.p P)),
      ∀ {U : Set Space} {ε : ℝ} (b : Perturb.Profile U ε) (d : ε ≤ 1),
        Measured s a.p P z p k D (Λ*R) (b.modulate d w) u₀ := by
  obtain ⟨B,J,R,_,_,_,_,m,_,r,_,_,_,f⟩ := h.common
  obtain ⟨M,J₀,columns⟩ := Mild.Column.shared x y
  obtain ⟨P,P₀,_,N,Q,mp,jp,hc,hq,hp,h0,_,hn,hQ,d,sources⟩ :=
    h.enlarge (max (2*B.A) M) (max J J₀)
  have big : 2*B.A ≤ P.A := (le_max_left _ _).trans mp
  have hj : J ≤ P₀ := (le_max_left _ _).trans jp
  refine ⟨P,P₀,R,N,Q,columns.enlarge ((le_max_right _ _).trans mp)
    ((le_max_right _ _).trans jp),hc,hq,hp,h0,r,hn,hQ,d,?_⟩
  intro Λ pΛ
  obtain ⟨w,u₀,init,kernels⟩ := f Λ pΛ
  have ready : ∀ {U : Set Space} {ε : ℝ} (b : Perturb.Profile U ε) (d : ε ≤ 1),
      Prepared e P.A P₀ (Λ*R) (b.modulate d w) u₀ := by
    intro U ε b d
    have st := b.start d init.1.1 init.2.1
    exact ⟨{ enlarge_start st hj with box := st.box.mono big },init.1.2⟩
  refine ⟨w,u₀,init.enlarge (by linarith) hj,ready,?_⟩
  intro k
  obtain ⟨D,bg,_⟩ := kernels k
  refine ⟨D,bg,?_⟩
  intro F g s
  obtain ⟨z,_⟩ := sources F g
  refine ⟨z,?_⟩
  intro U ε b db rate hrate δ pd
  obtain ⟨start,real,div⟩ := ready b db
  obtain ⟨u,t,burn⟩ := z.pulse hrate masses masses_pos k p D pd
    (enlarge_start start hQ) real div
  exact ⟨u,t,burn,s.follows_of_pulse a.p P hn le_rfl burn⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
