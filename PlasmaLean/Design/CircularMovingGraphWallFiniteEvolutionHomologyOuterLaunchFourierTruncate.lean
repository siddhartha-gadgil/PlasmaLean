/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFourierFinite

/-! # Uniform first-derivative convergence of synthesized angular tests -/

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

namespace LaunchTest

open Outer.Affine Outer.Slip




namespace FourierTest

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : (Plane → ℝ) → E} {L : (Plane → ℝ) → ℝ}

theorem deriv_period {f : Plane → ℝ} (p : Periodic f) :
    (∀ x y, fderiv ℝ f (x+2*π,y) = fderiv ℝ f (x,y)) ∧
    (∀ x y, fderiv ℝ f (x,y+2*π) = fderiv ℝ f (x,y)) := by
  have shift (a : Plane) (h : ∀ q, f (q+a) = f q) (q : Plane) :
      fderiv ℝ f (q+a) = fderiv ℝ f q := by
    rw [← fderiv_comp_add_right,funext h]
  exact ⟨fun x y => by simpa using shift (2*π,0) (by rintro ⟨u,v⟩; simp [p.first]) (x,y),
    fun x y => by simpa using shift (0,2*π) (by rintro ⟨u,v⟩; simp [p.second]) (x,y)⟩

theorem derivative_continuous :
    Continuous (fun p : ScalarModes × Plane => fderiv ℝ (synthesis 6 p.1) p.2) := by
  let J := fun p : ScalarModes × Plane => synthesis 6 p.1 p.2
  have c : ContDiff ℝ 1 J := synthesis_joint (m:=1) (by norm_num)
  let i := ContinuousLinearMap.inr ℝ ScalarModes Plane
  have e (p : ScalarModes × Plane) : fderiv ℝ (synthesis 6 p.1) p.2 =
      (fderiv ℝ J p).comp i := by
    have g : HasFDerivAt (fun z : Plane => (p.1,z)) i p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id _)
    exact (((c.differentiable (by norm_num)) p).hasFDerivAt.comp p.2 g).fderiv
  simp only [e]
  exact (c.continuous_fderiv (by norm_num)).clm_comp continuous_const

theorem cell_bound {F : Plane → ℝ} (p : Periodic F) {ε : ℝ}
    (u : ∀ z ∈ Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π), F z < ε)
    (q : Plane) : F q < ε := by
  obtain ⟨x,y⟩ := q
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos x 0
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos y 0
  rw [zero_add] at hn hk
  have ex : Function.Periodic (fun s => F (s,y-k • (2*π))) (2*π) := fun _ => p.first _ _
  have ey : Function.Periodic (fun t => F (x,t)) (2*π) := p.second x
  have e := (ex.sub_zsmul_eq (x := x) n).trans (ey.sub_zsmul_eq (x := y) k)
  exact e ▸ u _ ⟨Ico_subset_Icc_self hn,Ico_subset_Icc_self hk⟩

theorem truncation_close (x : ScalarModes) {ε : ℝ} (p : 0 < ε) :
    ∃ n, Close (synthesis 6 x) (synthesis 6 (partialModes x n)) ε := by
  let F := fun z : ScalarModes × Plane =>
    max ‖synthesis 6 x z.2 - synthesis 6 z.1 z.2‖
      ‖fderiv ℝ (synthesis 6 x) z.2 - fderiv ℝ (synthesis 6 z.1) z.2‖
  have c : ContDiff ℝ 2 (synthesis 6 x) := synthesis_smooth (m:=2) (by norm_num) _
  have h : Continuous F := ((c.continuous.comp continuous_snd).sub
    (synthesis_joint (s:=6) (m:=2) (by norm_num)).continuous).norm.max
    ((((c.continuous_fderiv (by norm_num)).comp continuous_snd).sub derivative_continuous).norm)
  let S := Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π)
  have cp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have u : {x} ×ˢ S ⊆ F ⁻¹' Iio ε := by
    rintro ⟨y,q⟩ ⟨rfl : y = x,_⟩
    simp [F,p]
  obtain ⟨U,V,oU,_,e,d,b⟩ := generalized_tube_lemma isCompact_singleton cp
    (isOpen_Iio.preimage h) u
  obtain ⟨n,hn⟩ := ((partial_tendsto x).eventually
    (oU.eventually_mem (e (mem_singleton x)))).exists
  let y := partialModes x n
  have s := synthesis_periodic (s:=6)
  have t : Periodic (fun q => F (y,q)) := by
    constructor <;> intro a b <;>
      simp only [F,(s x).first,(s x).second,(s y).first,(s y).second,(deriv_period (s x)).1,
        (deriv_period (s x)).2,(deriv_period (s y)).1,(deriv_period (s y)).2]
  refine ⟨n,fun q => ?_⟩
  exact max_le_iff.mp (cell_bound t (fun z hz => b (show (y,z) ∈ U ×ˢ V from ⟨hn,d hz⟩)) q).le

theorem smooth (a : SmoothOrbit M L) {f : Plane → ℝ} (cf : Continuous f)
    (load : ∀ k, realLoad f k = L (probe k)) {h : Plane → ℝ} (ch : ContDiff ℝ ∞ h)
    (ph : Periodic h) : Represents L f h := by
  obtain ⟨x,rfl⟩ := synthesis_inversion (s:=6) (by norm_num) ch.continuous ph
    (realLoad_summable 6 ch ph)
  apply limit a cf (ch.of_le (by simp)) ph
  intro ε p
  obtain ⟨n,c⟩ := truncation_close x p
  refine ⟨_,synthesis_smooth (m:=2) (s:=6) (by norm_num) _,synthesis_periodic _,?_,c⟩
  rw [partial_eq]
  exact polynomial a cf load (square_symm _) _

end FourierTest

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
