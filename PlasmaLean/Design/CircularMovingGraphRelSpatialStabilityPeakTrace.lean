/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakSample

/-! # Physical momentum support at every closed time of the weak kinetic trace -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}


namespace Peak

open Rel.Transfer.Sensors (shift)
open Pulse.Every PathCap
variable {X C C₀ : ℝ}

theorem Late.slices (late : Late r C) (p : 0 ≤ P.A+10*N) :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10), ∃ f,
      Every.Slice (Every.envelope P (P.A+10*N) (Λ*R+10) C) (Stability.rhs r) t f := by
  filter_upwards [Every.good r.whole p,ae_all_iff.mpr late.sample] with t k d
  obtain ⟨f,j,e⟩ := k
  refine ⟨f,j.meas,?_,j.test⟩
  have q : ∀ᵐ z ∂Species.ν, z.2.2 ∈ closedBall 0 L → C < ‖z.2.2‖ → f z = 0 := by
    have m : MeasurableSet {z : Phase | z.2.2 ∈ closedBall 0 L → C < ‖z.2.2‖ → f z = 0} := by
      simp only [imp_iff_not_or]
      exact (measurableSet_closedBall.preimage measurable_snd.snd).compl.union
        ((measurableSet_lt measurable_const measurable_snd.snd.norm).compl.union
          (measurableSet_eq_fun j.meas measurable_const))
    apply (Measure.ae_prod_iff_ae_ae m).mpr
    filter_upwards [e,ae_all_iff.mpr d] with x hx g
    apply (Measure.ae_prod_iff_ae_ae
      (m.preimage ((measurable_const (a:=x)).prodMk measurable_id))).mpr
    rw [Measure.ae_count_iff]
    intro i
    filter_upwards [species_ae hx i,(ae_restrict_iff' measurableSet_closedBall).mp (g i),
      (ae_restrict_iff' measurableSet_closedBall).mp (Stability.slot r (WithLp.toLp 2 (t,x)) i)]
      with y b h a h' b'
    exact b.symm.trans ((a h').trans (h h' b'))
  filter_upwards [q,j.bound] with z h a
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (env_iff P p z _).mp a
  refine (env_iff P p z _).mpr ⟨h₁,h₂,?_,h₄⟩
  intro u
  by_cases y : z.2.2 ∈ closedBall 0 L
  · exact h y (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr u))
  exact h₃ y

theorem Late.closed (late : Late r C) (c : Continuous H) (sg : Sample.Singular L rate)
    (tr : Traced r u) {t : ℝ} (ht : t ∈ Icc 0 10) :
    ∀ᵐ x, ∀ᵐ y ∂Species.μ, y.2 ∉ closedBall 0 C → u t x y = 0 := by
  have p := add_nonneg P.hA (mul_nonneg pt (r.run 0).source.safe.growth)
  have m := memLp_one_iff_integrable.mp (env_lp P p (Λ*R+10) C 1)
  have q := env_lp P p (Λ*R+10) C 2
  have a : Continuous (H ∘ Dilation.back Λ) := by unfold Dilation.back; fun_prop
  have cb : ∀ φ, Pulse.Test φ → (∀ i, ContDiff ℝ 2 (φ i)) →
      ContinuousOn (Stability.rhs r φ) (Icc 0 10) :=
    fun _ => Every.rhs r.whole pt p a.measurable
      ((a.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
      masses_pos r.meas sg
  obtain ⟨f,k⟩ := Every.slices (by norm_num) m q cb (late.slices p) ht
  filter_upwards [Stability.identify tr ht m k,Measure.ae_ae_of_ae_prod k.bound] with x e b
  filter_upwards [e,b] with y h d g
  exact h.trans (((env_iff P p (x,y) _).mp d).2.2.1 g)

theorem Works.closed (proof : Works r X) (c : Continuous H) (sg : Sample.Singular L rate)
    (tr : Traced r u) {t : ℝ} (ht : t ∈ Icc 0 10) :
    ∀ᵐ x, ∀ᵐ y ∂Species.μ, y.2 ∉ closedBall 0 (physical e P₀ Q X) → u t x y = 0 :=
  proof.late.closed c sg tr ht

end Peak
end Stability
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
