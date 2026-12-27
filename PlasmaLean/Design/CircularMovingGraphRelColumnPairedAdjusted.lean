/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedBand

/-! # Moving the electric floor term by simultaneous rotations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace Absorption

variable {W : Y × Y → ℝ} {E B : ℝ → Space} {η L P A : ℝ}

def adjusted (η : ℝ) (W W' : Y × Y → ℝ) (ν U : Y → ℝ) (V : Y → Y)
    (Q D : Y → ℝ) (C : Fin 3 → Y → ℝ) (F : ℝ → Space) (x : Y × Y) :=
  let d := increment η U x
  (W' x + fderiv ℝ W x (pairedDrift V x)) * phi (radius η x.1) d +
    joint η W (radius η) ν U F C x +
    W x * n (radius η x.1) d * (increment η Q x + increment η D x)

theorem floor_scale (η : ℝ) (W : Y × Y → ℝ) (R U : Y → ℝ) (E : ℝ → Space)
    (q : ℝ) (x : Y × Y) :
    floorFlux η W R U (fun z => q • E z) x = q * floorFlux η W R U E x := by
  simp only [floorFlux,real_inner_smul_left,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem adjusted_integral (w : Band η P L W) (c : ContDiff ℝ ∞ W) (k : HasCompactSupport W)
    (W' : Y × Y → ℝ) (ν : Y → ℝ) (U : Y → ℝ) (u : ContDiff ℝ ∞ U)
    (e : ℝ) (i : Fin 6) (B : ℝ → Space)
    (me : Measurable E) (bd : ∀ z, ‖E z‖ ≤ A)
    (Q D : Y → ℝ) (C : Fin 3 → Y → ℝ) :
    let V := velocityField e E B i
    let F := fun z => charges e i • E z
    let H := pairedSpace η W W' (radius η) ν U V Q D C
    let G := adjusted η W W' ν U V Q D C F
    Integrable H → Integrable G ∧ (∫ x, H x) = ∫ x, G x := by
  intro V F H G j
  let R := radius η
  let J (x : Y × Y) := W x * (m (R x.1) (increment η U x) / R x.1^2) *
    fderiv ℝ R x.1 (V x.1)
  obtain ⟨s,l,r⟩ := radius_floor η c k w.width (fun x h => (w.low x h).le)
    u e B i me bd
  have f : Integrable J := s
  have eq : G = (H + J) - fun x => charges e i / 2 * floorFlux η W R U E x := by
    funext x
    simp only [G,adjusted,F,joint,floor_scale,H,pairedSpace,J,R,Pi.add_apply,Pi.sub_apply]
    ring
  rw [eq]
  refine ⟨(j.add f).sub (l.const_mul _),?_⟩
  erw [integral_sub (j.add f) (l.const_mul _),integral_add j f,integral_const_mul]
  change -(∫ x, J x) = -(charges e i / 2) * ∫ x, floorFlux η W R U E x at r
  linarith only [r]

end Absorption

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
