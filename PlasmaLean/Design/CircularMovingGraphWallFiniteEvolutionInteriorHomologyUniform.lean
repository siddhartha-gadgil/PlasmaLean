/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorHomologyEnergy

/-! # Uniform existence of a homologous transition layer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

variable {φ : Space → ℝ} {Ω K S : Set Space} {B : Space → Space} {μ p ρ γ : ℝ}
    {x y : Space} {k t T τ L C : ℝ} {u : ℝ → Profile MHD.Index} {χ : Space → ℝ}
    {I : Set ℝ} {Z : ℝ → ℝ → Profile MHD.Index}

def cap (L k : ℝ) := min L (max (-L) k)

theorem cap_mem (p : 0 < L) (k : ℝ) : cap L k ∈ Icc (-L) L :=
  ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩

theorem cap_continuous (L : ℝ) : Continuous (cap L) :=
  continuous_const.min (continuous_const.max continuous_id)

theorem cap_fixed (h : k ∈ Icc (-L) L) : cap L k = k := by
  rw [cap,max_eq_right h.1,min_eq_right h.2]

theorem limit_of_static (h : ContDiff ℝ ∞ φ) (ks : HasCompactSupport φ)
    (d : ContinuousJets Z T) (m : τ < T)
    (y : ∀ t ∈ Icc (-τ) τ, EqOn (Z 0 t) (MHD.quiet B t) (Drift.band φ (1/8) (7/8))) :
    EquilibriumLimit φ B Z τ := by
  intro ε e
  have k : IsCompact (Drift.buffer φ) := Drift.band_compact h ks (by norm_num) _
  have p (z) (hz : z ∈ Icc (-τ) τ ×ˢ Drift.buffer φ) : |z.1| < T :=
    (abs_le.mpr hz.1).trans_lt m
  obtain ⟨δ,pδ,q⟩ := Metric.mem_nhds_iff.mp
    (MHD.compact_jet d 0 (isCompact_Icc.prod k) p e)
  refine ⟨δ,pδ,?_⟩
  intro c hc i w hw t ht x hx
  rw [← MHD.jet_equal ((y t ht).eventuallyEq_of_mem ((Drift.band_open h _ _).mem_nhds hx))]
  exact q (mem_ball_zero_iff.mpr (show ‖c‖ < δ from hc)) i w hw (t,x) ⟨ht,Drift.in_buffer hx⟩


/-- A common pulse for expansion, contraction, and rest. Only the
moving-interface stress balance will need the exponent four thirds.
The shell equations themselves hold for every γ greater than one. -/
theorem uniform_layer (L : ℝ) (pL : 0 < L) (gas : MHD.Gas μ p ρ γ)
    (hφ : ContDiff ℝ ∞ φ) (ks : HasCompactSupport φ) (o : IsOpen Ω) (s : Side Ω B)
    (inc : {x | φ x ∈ Icc (1/10) (9/10)} ⊆ Ω) :
    ∃ T > (0:ℝ), ∃ C > (0:ℝ), ∃ Z : ℝ → ℝ → Profile MHD.Index,
      (∀ k ∈ Icc (-L) L,
        Layer φ k (Icc (-T) T) B μ p ρ γ (MHD.N (Z k)) (MHD.U (Z k)) (MHD.G (Z k)) ∧
        EqOn (MHD.U (Z k) 0) (ramp φ k) (Drift.band φ (1/8) (7/8)) ∧
        (∀ t ∈ Icc (-T) T, ∀ x ∈ Drift.band φ (1/8) (7/8), ‖MHD.U (Z k) t x‖ ≤ C)) ∧
      EquilibriumLimit φ B Z T ∧ (∀ k, ∀ t ∈ Icc (-T) T, ContDiff ℝ 4 (Z k t)) := by
  have k : IsCompact (Drift.buffer φ) := Drift.band_compact hφ ks (by norm_num) _
  obtain ⟨χ,a,b,m,j⟩ := Drift.cutoff_exists k o inc
  have e (x) (hx : x ∈ Drift.buffer φ) : χ x = 1 := (j x hx).eq_of_nhds

  obtain ⟨R,d⟩ := (isCompact_Icc (a := -L) (b := L)).exists_bound_of_continuousOn
    (energy_continuous μ p ρ γ χ φ B).continuousOn
  let F : ℝ → Sublevel (MHD.metric μ p ρ γ) R :=
    fun c => ⟨data χ φ (cap L c) B,data_smooth hφ o s a m _,b.smul_right,
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (d _ (cap_mem pL c)))⟩
  have f : Continuous F :=
    ((data_continuous χ φ B).comp (cap_continuous L)).subtype_mk _
  obtain ⟨T,pt,C,pc,Y,y,g,reg⟩ := Drift.wellposed_four (MHD.matrix_symm gas a b) R
  let Z := Y ∘ F
  have cont : ContinuousJets Z T := by
    intro c t ht x i w hw
    exact (g (F c) t ht x i w hw).comp (x := (c,t,x))
        ((f.comp continuous_fst).prodMk continuous_snd).continuousAt
  have solver (c : ℝ) (hc : c ∈ Icc (-L) L) :
      Solves (MHD.matrix μ p ρ γ χ) (data χ φ c B) T (Z c) ∧ UniformJets (Z c) T C := by
    have h : (F c).val = data χ φ c B := by
      change data χ φ (cap L c) B = _
      rw [cap_fixed hc]
    exact ⟨h ▸ (y (F c)).1,(y (F c)).2⟩
  obtain ⟨τ,r,v⟩ := uniform_edges gas a b hφ ks e o s inc pL pt pc
  refine ⟨τ,r.1,3*C,by positivity,Z,?_,?_,fun c _ ht =>
    reg (F c) _ ((abs_le.mpr ht).trans_lt r.2)⟩
  · intro c hc
    have u := hc
    obtain ⟨sol,w⟩ := solver c u
    obtain ⟨h,z⟩ := recover_layer gas hφ ks e s inc sol r (v u sol w).1
    exact ⟨h,z,fun _ ht x _ =>
      Drift.speed_bound w pc ((abs_le.mpr ht).trans_lt r.2) x⟩
  have p₀ : (0:ℝ) ∈ Icc (-L) L := ⟨neg_nonpos.mpr pL.le,pL.le⟩
  obtain ⟨n,z⟩ := solver _ p₀
  exact limit_of_static hφ ks cont r.2 ((v p₀ n z).2 rfl)

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
