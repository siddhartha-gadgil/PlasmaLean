/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterCut

/-! # A regular comparison chart for a time-dependent moving center -/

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

namespace Outer

namespace Affine

variable {R : ℝ → Space ≃ₜ Space} {D E W : Set Space}
    {s t r δ L M μ p q γ : ℝ} {V X B : Space → Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d e : ℝ × Space} {c : Space}


structure Comparison (E W : Set Space) (R : ℝ → Space ≃ₜ Space) (φ : Space → ℝ)
    (f : ℝ → ℝ × Space) (M : ℝ) : Prop where
  cut : Drift.Cut φ E W
  path : ContDiff ℝ 2 f
  launch : f 0 = 0
  scale : ∀ t, 0 < 1+(f t).1
  charts : ∀ t, Chart W (lift φ (f t)) (R t)
  bound : ∀ t, Size (lift φ (f t)) (M * ‖f t‖)
  positive : 0 < M

theorem comparison (b : IsCompact (closure E)) (o : IsOpen W) (m : closure E ⊆ W)
    (g : ContDiff ℝ 2 f) (z : f 0 = 0) :
    ∃ R φ F M, Comparison E W R φ F M ∧
      ∃ δ > (0:ℝ), ∀ t, ‖f t‖ < δ → F t = f t := by
  obtain ⟨φ,k⟩ := Drift.exists_cut b o m
  obtain ⟨M,p,d⟩ := lift_bound k
  obtain ⟨δ,a,h⟩ := charts
  let η := min (1/2) (δ/M)
  have r : 0 < η := lt_min (by norm_num) (div_pos a p)
  obtain ⟨G,i,l,j⟩ := trim r
  let F := G ∘ f
  have u (t : ℝ) : ‖F t‖ ≤ η := l _
  have q (t) : M * ‖F t‖ ≤ δ :=
    (mul_comm _ _).trans_le ((le_div_iff₀ p).mp ((u t).trans (min_le_right _ _)))
  have y (t) : ContDiff ℝ 2 (lift φ (F t)) :=
    (k.smooth.of_le (by norm_num : (2:ℕ∞ω) ≤ ∞)).smul (smooth _)
  have x (t) : tsupport (lift φ (F t)) ⊆ W := (tsupport_smul_subset_left φ _).trans k.shell
  choose R e using fun t => h (q t) (y t) (d _) (x t)
  refine ⟨R,φ,F,M,⟨k,i.comp g,?_,?_,e,fun _ => d _,p⟩,η/2,half_pos r,
    fun _ h => j _ h⟩
  · rw [show F 0 = G (f 0) from rfl,z,j 0 (by simpa using half_pos r)]
  intro t
  have s := (norm_fst_le (F t)).trans ((u t).trans (min_le_left _ _))
  rw [Real.norm_eq_abs] at s
  linarith only [(abs_le.mp s).1]

namespace Comparison

variable (a : Comparison E W R φ f M)
include a

theorem regular : Regular R := by
  have g : (fun z : ℝ × Space => R z.1 z.2) =
      fun z => z.2 + φ z.2 • ((f z.1).1 • z.2 + (f z.1).2) :=
    funext fun z => (a.charts z.1).chart _
  rw [Regular,g]
  have k := a.path.comp (contDiff_fst (F:=Space))
  exact contDiff_snd.add (((a.cut.smooth.of_le (by norm_num :
    (2:ℕ∞ω) ≤ ∞)).comp contDiff_snd).smul ((k.fst.smul contDiff_snd).add k.snd))

theorem base : R 0 = Homeomorph.refl _ := by
  ext1 x
  rw [(a.charts 0).chart,a.launch]
  simp [lift,change]

theorem applied (t : ℝ) (hx : x ∈ closure E) : R t x = move (f t) x := by
  rw [(a.charts t).chart,move_eq,lift,Pi.smul_apply',a.cut.core hx,Pi.one_apply,one_smul]

theorem support (t : ℝ) : tsupport (lift φ (f t)) ⊆ W :=
  (tsupport_smul_subset_left φ _).trans a.cut.shell

theorem smooth_lift (t : ℝ) : ContDiff ℝ 2 (lift φ (f t)) :=
  (a.cut.smooth.of_le (by norm_num : (2:ℕ∞ω) ≤ ∞)).smul (smooth _)

end Comparison

end Affine

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
