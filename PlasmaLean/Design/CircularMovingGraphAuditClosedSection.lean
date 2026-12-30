/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditReferenceWall
public import PlasmaLean.Design.CircularMovingGraphAuditSeed
public import PlasmaLean.Design.CircularMovingGraphDiskReturn
public import PlasmaLean.Design.CircularMovingGraphInteriorDynamics
public import PlasmaLean.Design.CircularMovingGraphSolidSection
public import PlasmaLean.Design.CircularPersistSlice

/-! # The actual filled section disk and invariance under a positive field scaling -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

open CoilControl

namespace ReferenceAudit

variable {P : Poly} {l d T : ℝ} {B : Space → Space}

def Disk (s : InteriorSeed P) : Set Plane := TauCeti.filledHull (range s.d.Z)

/-- This is the whole closed Jordan disk. The identification with the
unit disk takes the circle onto exactly the section used in the twist chart. -/
theorem disk_chart (s : InteriorSeed P) :
    ∃ e : ℂ ≃ₜ Plane, e '' closedBall 0 1 = Disk s ∧
      e '' sphere 0 1 = range s.d.Z ∧
      (IsCompact (closure (core s.R s.z)) → circle 0 ∈ core s.R s.z → 0 ∈ interior (Disk s)) ∧
      ∀ y ∈ Disk s, 0 < 1+y.1 := by
  obtain ⟨u⟩ := Solid.sweep s.tor.2.2.2.2.1
  let f := u.base Solid.first
  let e := f.trans (Complex.equivRealProdCLM.toHomeomorph.trans
    (Homeomorph.subRight ((1,0) : Plane)))
  have val (z : ℂ) : e z = ((f z).re-1,(f z).im) := by
    change ((f z).re,(f z).im) - ((1,0) : Plane) = _
    simp
  have rim (a : ℝ) : e (Circle.exp a) = slice s.R s.z (a,0) := by
    rw [val]
    unfold f
    rw [u.curve]
    simp [Solid.first,Solid.sectionAt,slice]
  have bound : e '' sphere 0 1 = range s.d.Z := by
    rw [← slice_range s.d s.launch]
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      obtain ⟨a,ha⟩ := Circle.exp_surjective (⟨z,hz⟩ : Circle)
      exact ⟨a,(rim a).symm.trans (congrArg (fun u : Circle => e u) ha)⟩
    rintro _ ⟨a,rfl⟩
    exact ⟨Circle.exp a,(Circle.exp a).property,rim a⟩
  have proper (S : Set ℂ) : Bornology.IsBounded (e '' S) ↔ Bornology.IsBounded S := by
    constructor
    · intro h
      apply (h.isCompact_closure.image e.symm.continuous).isBounded.subset
      intro x hx
      exact ⟨e x,subset_closure (mem_image_of_mem _ hx),e.symm_apply_apply x⟩
    exact fun h => (h.isCompact_closure.image e.continuous).isBounded.subset (image_mono subset_closure)
  have eq : e '' closedBall 0 1 = Disk s := by
    rw [Disk,← bound,← e.image_filledHull proper,TauCeti.filledHull_sphere _ zero_le_one]
  refine ⟨e,eq,bound,?_,?_⟩
  · intro cp origin
    let g := Complex.equivRealProdCLM.toHomeomorph.trans (Homeomorph.subRight ((1,0) : Plane))
    let v := Circle.exp (Solid.first : ℝ)
    have openC : IsOpen (Solid.cut s.R s.z v) := by
      have op : IsOpen (core s.R s.z) :=
        s.tor.2.2.2.2.1.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
      exact (isOpen_lt continuous_const Complex.continuous_re).inter
        (op.preimage (Solid.pack_cont.comp ((continuous_const (y := v)).prodMk continuous_id)))
    have mem : (1:ℂ) ∈ Solid.cut s.R s.z v := by
      refine ⟨by simp,?_⟩
      change Solid.spine (Circle.exp 0) ∈ _
      rwa [Solid.spine_eq]
    have inc : g '' Solid.cut s.R s.z v ⊆ Disk s := by
      rw [← eq]
      change _ ⊆ (g ∘ f) '' _
      rw [image_comp]
      exact image_mono (Solid.cut_inside s.tor.2.2.2.2.1 (s.tor.2.1 1 one_pos).R_pos cp u Solid.first)
    apply interior_maximal inc (g.isOpenMap _ openC)
    refine ⟨1,mem,?_⟩
    change ((1:ℂ).re,(1:ℂ).im) - ((1,0) : Plane) = 0
    simp
  rw [← eq]
  rintro _ ⟨z,hz,rfl⟩
  rw [val]
  simpa only [add_sub_cancel] using (show 0 < 1+((f z).re-1) by
    rw [add_sub_cancel]
    exact u.pos (s.tor.2.1 1 one_pos).R_pos Solid.first ⟨z,hz⟩)

/-- Multiplication by a positive constant does not change the
azimuth-parameterized initial value problem or its return map. -/
theorem speed_scale (pl : 0 < l) : speedOf (l • B) = speedOf B := by
  funext t y
  have a (x : Space) : angular t (l • x) = l * angular t x := by
    simp [angular]; ring
  have r (x : Space) : Axis.radial t (l • x) = l * Axis.radial t x := by
    simp [Axis.radial]; ring
  simp only [speedOf,Pi.smul_apply,a,r,PiLp.smul_apply,smul_eq_mul]
  rw [mul_left_comm (1 + y.1) l,mul_left_comm (1 + y.1) l,
    mul_div_mul_left _ _ pl.ne',mul_div_mul_left _ _ pl.ne']

theorem back_scale (pl : 0 < l) : back (l • B) T = back B T := by
  funext y
  have eq : Path (l • B) T y = Path B T y := by
    unfold Path
    rw [speed_scale pl]
  unfold back
  rw [eq]

theorem travels_scale {V : Set Space} {y : Plane} (tr : Travels V B T y) (pl : 0 < l) :
    Travels V (l • B) T y := by
  obtain ⟨u,e,f,h⟩ := tr
  refine ⟨u,e,by rwa [back_scale pl],?_⟩
  intro t ht
  obtain ⟨a,b,c⟩ := h t ht
  refine ⟨by rwa [speed_scale pl],b,?_⟩
  rw [Pi.smul_apply,show ∀ x : Space, angular t (l • x) = l * angular t x by
    intro x; simp [angular]; ring]
  exact mul_pos pl c
end ReferenceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
