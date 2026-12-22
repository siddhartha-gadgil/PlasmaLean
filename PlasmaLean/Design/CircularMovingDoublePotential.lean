/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingNewtonRepresentation
public import PlasmaLean.Design.CircularMovingKernelPressure

/-! # Interior double layer by cancellation of the two normal traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newtonian
open Fields Set Filter Topology MeasureTheory Metric
open Fields.QSRank Vacuum SmoothBoundary


open Construction.Flow Construction.Flow.Persist Axis Construction.Flow.PhaseData

theorem core_source (i : CurvedFace)
    (out : i.Outward (core i.R i.z)) (axis : circle 0 ∈ core i.R i.z)
    (cp : IsCompact (closure (core i.R i.z)))
    (a b : Potential (core i.R i.z)) :
    SmoothBoundary.cell ((a.u ∘ i.toTestFace.map) * flux i b.Y) -
    SmoothBoundary.cell ((b.u ∘ i.toTestFace.map) * flux i a.Y) =
      -(∫ x in core i.R i.z, fieldDiv (a.pairFlux b) x) := by
  have c (u v : Potential (core i.R i.z)) :
      Continuous ((u.u ∘ i.toTestFace.map) * flux i v.Y) :=
    (u.cu.continuous.comp i.ak.continuous).mul (flux_cont i v.cy.continuous)
  rw [cell_eq (c a b),cell_eq (c b a),
    ← integral_sub (cell_integrable (c a b)) (cell_integrable (c b a)),core_gauss i out axis cp (a.pair_reg b),neg_neg]
  apply integral_congr_ae
  filter_upwards with q
  simp only [flux,Pi.mul_apply,Function.comp_apply,Potential.pairFlux,
    inner_sub_left,real_inner_smul_left]
  ring


theorem double_potential (i : CurvedFace)
    (out : i.Outward (core i.R i.z)) (axis : circle 0 ∈ core i.R i.z)
    (cp : IsCompact (closure (core i.R i.z)))
    (a : HarmonicSide (core i.R i.z)) (b : HarmonicSide (core i.R i.z)ᶜ)
    (mb : MemLp b.Y 2 (volume.restrict (core i.R i.z)ᶜ))
    (matchN : flux i b.Y = flux i a.Y) :
    EqOn (fun y => SmoothBoundary.cell (((b.u - a.u) ∘ i.toTestFace.map) *
      flux i (fun x => -inverseCube (x-y))))
      (fun y => -mass * a.u y) (core i.R i.z) := by
  intro y hy
  let D := core i.R i.z
  have op : IsOpen D :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  obtain ⟨δ,pd,sub⟩ := Metric.isOpen_iff.mp op y hy
  have bd (x) (hx : x ∈ Dᶜ) : δ ≤ ‖x-y‖ := by
    by_contra! h
    exact hx (sub (by rwa [mem_ball,dist_eq_norm]))
  refine tendsto_nhds_unique tendsto_const_nhds ((density_limit y a.cu.continuous).congr' ?_)
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds pd).filter_mono nhdsWithin_le_nhds]
    with r hr rd
  change 0 < r at hr
  let t := pole D y hr
  let s := pole Dᶜ y hr
  have eq : EqOn (fieldDiv (a.potential.pairFlux t)) (fun x => a.u x * -density y r x) D := by
    intro x hx
    rw [Potential.pair_div _ _ x hx]
    change a.u x * fieldDiv (pole D y hr).Y x - t.u x * fieldDiv a.Y x = _
    rw [pole_div,a.harm x hx,mul_zero,sub_zero]
    rfl
  have ez : EqOn (fieldDiv (b.potential.pairFlux s)) (fun _ => 0) Dᶜ := by
    intro x hx
    rw [Potential.pair_div _ _ x hx]
    change b.u x * fieldDiv (pole Dᶜ y hr).Y x - s.u x * fieldDiv b.Y x = 0
    rw [pole_div,b.harm x hx]
    change b.u x * -density y r x - s.u x * 0 = 0
    simp [density_zero hr (rd.le.trans (bd x hx))]
  have ae : fieldDiv (b.potential.pairFlux s) =ᵐ[volume.restrict Dᶜ] (fun _ => 0) :=
    (ae_restrict_mem op.measurableSet.compl).mono (fun _ hx => ez hx)
  have ig : IntegrableOn (fieldDiv (b.potential.pairFlux s)) Dᶜ :=
    (integrable_zero _ _ _).congr ae.symm
  have ex := source_identity i out axis cp b.potential s mb
    ((pole_memLp Dᶜ y hr).restrict _) (pole_pos Dᶜ y hr) ig
  have inside := core_source i out axis cp a.potential t
  rw [integral_congr_ae ae,integral_zero] at ex
  have ine : (∫ x in D, fieldDiv (a.potential.pairFlux t) x) =
      ∫ x, a.u x * -density y r x := by
    rw [setIntegral_congr_fun op.measurableSet eq]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [density_zero hr (rd.le.trans (bd x hx))]
  have ef : flux i (fun x => -inverseCube (x-y)) = flux i t.Y := by
    funext q
    have m : i.toTestFace.map q ∈ Dᶜ :=
      fun h => pathComponentIn_subset h (mem_range_self q)
    simp only [flux,t,(pole_outside D y hr (rd.le.trans (bd _ m))).2]
  rw [ef]
  have diff : (b.u - a.u) ∘ i.toTestFace.map = b.u ∘ i.toTestFace.map - a.u ∘ i.toTestFace.map := rfl
  rw [diff,sub_mul]
  have lin (f g : AnglePoint → ℝ) (cf : Continuous f) (cg : Continuous g) :
      SmoothBoundary.cell (f-g) = SmoothBoundary.cell f - SmoothBoundary.cell g := by
    rw [cell_eq (cf.sub cg),cell_eq cf,cell_eq cg]
    exact integral_sub (cell_integrable cf) (cell_integrable cg)
  rw [lin ((b.u ∘ i.toTestFace.map) * flux i t.Y) ((a.u ∘ i.toTestFace.map) * flux i t.Y) ((b.cu.continuous.comp i.ak.continuous).mul (flux_cont i t.cy.continuous))
    ((a.cu.continuous.comp i.ak.continuous).mul (flux_cont i t.cy.continuous))]
  change SmoothBoundary.cell ((b.u ∘ i.toTestFace.map) * flux i t.Y) -
    SmoothBoundary.cell ((t.u ∘ i.toTestFace.map) * flux i b.Y) = 0 at ex
  rw [matchN] at ex
  rw [ine] at inside
  unfold HarmonicSide.potential at inside
  dsimp only at inside
  linarith only [inside,ex]

end PlasmaLean.Circular.CoilControl.Newtonian
