/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchInclusion

/-! # Adjusting surface labels to match a prescribed initial normal velocity -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


variable {Q : ℝ → Space ≃ₜ Space} {P : Space → Space} {S : Set Space}

/-- A displacement into the original tube that corrects the first-order
difference in material labels. -/
def seek (Q : ℝ → Space ≃ₜ Space) (V : Space → Space) (t : ℝ) (x : Space) :=
  x + t • V x - (Q t x - x)

def offset (P : Space → Space) (Q : ℝ → Space ≃ₜ Space) (V : Space → Space)
    (t : ℝ) (x : Space) := Q t (P (seek Q V t x)) - x - t • V x

theorem smooth_seek (q : Regular Q) (c : ContDiff ℝ 2 V) :
    ContDiff ℝ 2 (Function.uncurry (seek Q V)) :=
  (contDiff_snd.add (contDiff_fst.smul (c.comp contDiff_snd))).sub (q.sub contDiff_snd)

theorem smooth_offset (a : Retract S P) (q : Regular Q) (c : ContDiff ℝ 2 V) :
    ContDiff ℝ 2 (Function.uncurry (offset P Q V)) :=
  ((q.comp (contDiff_fst.prodMk (a.smooth.comp (smooth_seek q c)))).sub
    contDiff_snd).sub (contDiff_fst.smul (c.comp contDiff_snd))

theorem labels (a : Retract S P) (q : Regular Q) (z : Q 0 = Homeomorph.refl _)
    (c : ContDiff ℝ 2 V) (k : IsCompact S) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ S, P (seek Q V t x) ∈ S := by
  let U := interior (P ⁻¹' S)
  have e : {(0:ℝ)} ×ˢ S ⊆ (Function.uncurry (seek Q V)) ⁻¹' U := by
    rintro ⟨t,x⟩ ⟨rfl : t = 0,hx⟩
    have i : x ∈ U := mem_interior_iff_mem_nhds.mpr (a.near _ hx)
    simpa [Function.uncurry,seek,z] using i
  have i : IsOpen ((Function.uncurry (seek Q V)) ⁻¹' U) :=
    isOpen_interior.preimage (smooth_seek q c).continuous
  obtain ⟨D,E,d,_,b,l,s⟩ := generalized_tube_lemma isCompact_singleton k i e
  filter_upwards [d.mem_nhds (b (mem_singleton _))] with t ht
  exact fun x hx => (show U ⊆ P ⁻¹' S from interior_subset) (@s (t,x) ⟨ht,l hx⟩)

theorem compose_rate {f : ℝ → Space} {w : Space} (q : Regular Q)
    (z : Q 0 = Homeomorph.refl _) (d : HasDerivAt f w 0) :
    HasDerivAt (fun t => Q t (f t)) (Material.velocity Q 0 (f 0) + w) 0 := by
  let L := fderiv ℝ (fun z : ℝ × Space => Q z.1 z.2) (0,f 0)
  have i : L (1,0) = Material.velocity Q 0 (f 0) :=
    (time_direction (Y:=fun t x => Q t x) q (by norm_num) 0 (f 0)).unique (rate_R q _ _)
  have h : L (0,w) = w := by
    rw [show L (0,w) = _ from Relative.vertical q 0 (f 0) w,Material.F,z]
    exact congrArg (fun A : Space →L[ℝ] Space => A w) (fderiv_id (𝕜:=ℝ))
  have l := (q.differentiable (by norm_num) (0,f 0)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id' _).prodMk d)
  have j : L (1,w) = Material.velocity Q 0 (f 0) + w := by
    rw [← i,← h,← map_add,h]
    simp
  rw [← j]
  exact l

include u

theorem offset_rate (a : Retract (range (Forms.torusMap v.S v.w)) P)
    (q : Regular Q) (z : Q 0 = Homeomorph.refl _)
    (h : ∀ y, let x := Forms.torusMap v.S v.w y
              ⟪V x - Material.velocity Q 0 x,movedNormal Ψ o y⟫ = 0)
    (hx : x ∈ range (Forms.torusMap v.S v.w)) :
    HasDerivAt (fun t => offset P Q V t x) 0 0 := by
  obtain ⟨y,rfl⟩ := hx
  let x := Forms.torusMap v.S v.w y
  have d := (hasDerivAt_id' (0:ℝ)).smul_const (V x)
  rw [one_smul] at d
  have e : HasDerivAt (fun t => seek Q V t x) (V x - Material.velocity Q 0 x) 0 :=
    (d.const_add x).fun_sub ((rate_R q _ _).sub_const x)
  have i := (a.smooth.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 e
  have b : seek Q V 0 x = x := by simp [seek,z]
  rw [b,tangent u a (h y)] at i
  have r := ((compose_rate q z i).sub_const x).fun_sub d
  rw [Function.comp_apply,b,a.returns (mem_range_self y),id,add_sub_cancel,sub_self] at r
  exact r

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
