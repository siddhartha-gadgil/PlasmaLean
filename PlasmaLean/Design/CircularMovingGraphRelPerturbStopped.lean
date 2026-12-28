/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPerturbCommon
public import PlasmaLean.Design.CircularMovingGraphRelColumnLaunchCommonStop

/-! # Regularized solutions with a fixed anisotropic launch -/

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

/-- The ceiling is chosen before the angular perturbation. The field
and reference distribution are shared by all regularizations. -/
theorem ControlledBurn.perturbed_stopped (b : ControlledBurn x y v H e T p) (pt : 0 < T) :
    ∃ (P : Parameters) (P₀ R N Q : ℝ), Mild.Column.Shared x y P.A P₀ ∧
      P.c = c ∧ P.q = 0.01 ∧ 0 < P.A ∧ 0 < P₀ ∧ 0 < R ∧ 0 ≤ N ∧ P₀ ≤ Q ∧
      ∃ d : 0 ≤ P.A+T*N, ∀ L > Q, ∀ F ≥ L, ∀ hi : Rel.Collision.A + 7000 ≤ F,
      let s := Sensors.radial (P.A+T*N) d F hi
      ∀ Λ, 0 < Λ → ∀ (rate : Fin 6 → ℝ → ℝ) (h : ∀ i, Measurable (rate i)),
      ∀ {U : Set Space} {ε : ℝ} (a : Perturb.Profile U ε) (da : ε ≤ 1),
      ∀ k : MaxwellGroup.Kernel, ∀ δ > 0,
      ∃ r : StoppedRun v H x y e T p P P₀ R N Q L s Λ k h δ ε,
        r.w = a.modulate da r.base := by
  obtain ⟨P,P₀,R,N,Q,shared,hc,hq,hp,h0,hr,hn,hQ,d,r⟩ := b.perturbed
  refine ⟨P,P₀,R,N,Q,shared,hc,hq,hp,h0,hr,hn,hQ,d,?_⟩
  intro L pl F fl hi s Λ pΛ rate h U ε a' da k δ pd
  obtain ⟨w,u₀,init,ready,kernels⟩ := r Λ pΛ
  obtain ⟨D,bg,sources⟩ := kernels k
  obtain ⟨z,runs⟩ := sources F hi
  obtain ⟨u,f,full,law⟩ := runs a' da rate h δ pd
  obtain ⟨S,ps,le,run,stop,support⟩ := full.stop pt pl
  have follow : s.follows a.p P (z.prefix le) h δ f :=
    fun t ht => law t (Icc_subset_Icc_right le ht)
  have cap : ∀ t ∈ Icc 0 S, P.A+t*N ≤ s.v.M :=
    fun _ ht => add_le_add_right (mul_le_mul_of_nonneg_right (ht.2.trans le) hn) _
  exact ⟨⟨a'.modulate da w,u₀,w,init,ready a' da,(a'.near da w).mono (subset_univ _) le_rfl,
    D,bg,z,u,f,full,S,ps,le,run,stop,support,follow,
    run.uncut_stop s a.p P stop follow cap rfl (Rel.Transfer.Window.outer_plateau _ d F) fl⟩,rfl⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
