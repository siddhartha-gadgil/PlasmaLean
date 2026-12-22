/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCurved

/-! # Surface weight and cylindrical chart for the pressure tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace

variable (i : CurvedFace)

theorem periodic_c2 : PeriodicC2Torus i.R i.z := by
  have s : ContDiff ℝ 2 (slice i.R i.z) := (slice_analytic i.ak).contDiff
  have p := i.emb.periodicTorus
  refine ⟨?_,s.snd,p.per_θ_R,p.per_θ_z,p.per_φ_R,p.per_φ_z⟩
  simpa [slice] using s.fst.add (contDiff_const (c := (1:ℝ)))

theorem area_smooth {n : WithTop ℕ∞} : ContDiff ℝ n i.area := by
  have d : ContDiff ℝ n (fderiv ℝ i.toTestFace.map) := i.ak.fderiv.contDiff
  have a := d.clm_apply (contDiff_const (c := ((1,0) : Plane)))
  have b := d.clm_apply (contDiff_const (c := ((0,1) : Plane)))
  exact (((a.inner ℝ a).mul (b.inner ℝ b)).sub ((a.inner ℝ b).pow 2)).sqrt
    (fun q => (surface_gram_pos (i.emb.immersion q)).ne')

def fluxWeight : Label := i.speed * i.area

theorem fluxWeight_pos (q : Plane) : 0 < i.fluxWeight q :=
  mul_pos (i.pos.trans_le (i.le q)) (jac_positive i.toClockFace q)

theorem fluxWeight_smooth {n : WithTop ℕ∞} : ContDiff ℝ n i.fluxWeight :=
  i.an.contDiff.mul i.area_smooth

theorem fluxWeight_period {d : Plane} (per : ∀ q, i.toTestFace.map (q+d) = i.toTestFace.map q)
    (q : Plane) : i.fluxWeight (q+d) = i.fluxWeight q := by
  simp only [fluxWeight,Pi.mul_apply,area,clock_periods i.vel d per q,jac_per per q]

theorem fluxWeight_a (x y : ℝ) : i.fluxWeight (x+2*π,y) = i.fluxWeight (x,y) := by
  simpa using i.fluxWeight_period i.emb.periodicTorus.torusMap_add_θ (x,y)

theorem fluxWeight_u (x y : ℝ) : i.fluxWeight (x,y+2*π) = i.fluxWeight (x,y) := by
  simpa using i.fluxWeight_period i.emb.periodicTorus.torusMap_add_φ (x,y)

theorem weighted {g : Label} (cg : ContDiff ℝ 2 g)
    (ga : ∀ x y, g (x+2*π,y) = g (x,y)) (gu : ∀ x y, g (x,y+2*π) = g (x,y)) :
    ContDiff ℝ 2 (i.fluxWeight*g) ∧
    (∀ x y, (i.fluxWeight*g) (x+2*π,y) = (i.fluxWeight*g) (x,y)) ∧
    (∀ x y, (i.fluxWeight*g) (x,y+2*π) = (i.fluxWeight*g) (x,y)) := by
  refine ⟨i.fluxWeight_smooth.mul cg,?_,?_⟩
  · simp only [Pi.mul_apply,i.fluxWeight_a,ga,implies_true]
  · simp only [Pi.mul_apply,i.fluxWeight_u,gu,implies_true]

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
