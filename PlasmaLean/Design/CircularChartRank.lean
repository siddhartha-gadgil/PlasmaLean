/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPhaseJacobian
public import PlasmaLean.Design.CircularParallelPullback
public import PlasmaLean.Design.CircularLineFlux

/-! # Full rank of the position and parallel velocity chart -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter Control
open scoped Topology

variable {p : Poly} {g : Flow p π} {θ : ℝ}

namespace PhaseData
variable (D : PhaseData g θ)


def state (x : ℝ × ℝ × Plane) : Euclid3 × ℝ := (D.spatial x,D.velocity x)

theorem state_smooth (hh : IsHarmonic p) (hp : Seed.Fits p) (u : ℝ) (n : ℕ) :
    ContDiffAt ℝ n D.state (u,2-cos θ,0) :=
  (D.spatial_smooth hh hp u n).prodMk (D.velocity_smooth u n)

private theorem line_kernel (hh : IsHarmonic p) (hp : Seed.Fits p) (u : ℝ)
    (v : ℝ × Plane) (h : fderiv ℝ (linePosition g) (D.angle (u,2-cos θ,0),0) v = 0) :
    v = 0 := by
  let x : ℝ × Plane := (2-cos θ,0)
  let t := D.angle (u,x)
  have ht := D.angle_inside u
  have flux := (line_flux g hh hp).self_of_nhds t ht v
  have b₁ := flux (0,0,1)
  have b₂ := flux (0,1,0)
  change fderiv ℝ (linePosition g) (t,0) v = 0 at h
  simp [h,triple,labelFlux,weight_axis hp] at b₁ b₂
  have b : v = v.1 • ((1,0) : ℝ × Plane) := by
    ext <;> simp [b₁,b₂]
  have cp := (linePosition_smooth g hh hp ht 1).differentiableAt (by simp)
  have dz := (g.solution.self_of_nhds.2 t (Ioo_subset_Icc_self ht)).1
  have eq : g.flightWeight x t = ‖arc p (t,g.u 0 t)‖ := by
    simp [flightWeight,length,ray,x]
    rfl
  have pos : 0 < g.flightWeight x t := by
    obtain ⟨_,_,_,_,_,_,_,_,pw,_⟩ := D.near.self_of_nhds
    apply pw
    rw [D.left,D.right]
    exact D.angle_mem u
  have ne : arc p (t,g.u 0 t) ≠ 0 := norm_pos_iff.mp (eq ▸ pos)
  have hn : fderiv ℝ (linePosition g) (t,0) (1,0) ≠ 0 := by
    rw [linePosition_angle cp dz]; exact ne
  rw [b,map_smul,smul_eq_zero] at h
  rw [b,h.resolve_right hn,zero_smul]

private theorem two_kernel (A B : ℝ × ℝ × Plane →L[ℝ] ℝ)
    (det : 0 < B (0,1,0)*A (1,0,0) - B (1,0,0)*A (0,1,0))
    (v : ℝ × ℝ × Plane) (ha : A v = 0) (hb : B v = 0) (hz : v.2.2 = 0) : v = 0 := by
  have eq : v = v.1 • ((1,0,0) : ℝ × ℝ × Plane) + v.2.1 • ((0,1,0) : ℝ × ℝ × Plane) := by
    apply Prod.ext
    · simp
    · apply Prod.ext <;> simp [hz]
  rw [eq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at ha hb
  have u : v.1 = 0 := by
    apply mul_left_cancel₀ det.ne'
    linear_combination B (0,1,0) * ha - A (0,1,0) * hb
  have b : v.2.1 = 0 := by
    apply mul_left_cancel₀ det.ne'
    linear_combination A (1,0,0) * hb - B (1,0,0) * ha
  rw [eq,u,b,zero_smul,zero_smul,zero_add]

theorem state_onto (hh : IsHarmonic p) (hp : Seed.Fits p) (u : ℝ) :
    ∀ᶠ x in 𝓝 (u,2-cos θ,(0:Plane)), Function.Surjective (fderiv ℝ D.state x) := by
  let x : ℝ × ℝ × Plane := (u,2-cos θ,0)
  have cp := (linePosition_smooth g hh hp (D.angle_inside u) 1).differentiableAt (by simp)
  have dt := (D.angle_smooth u 1).differentiableAt (by simp)
  have dv := (D.velocity_smooth u 1).differentiableAt (by simp)
  let L : ℝ × ℝ × Plane →L[ℝ] Plane :=
    (ContinuousLinearMap.snd ℝ ℝ Plane).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Plane))
  have dy := dt.hasFDerivAt.prodMk (L.hasFDerivAt (x := x))
  have inj : Function.Injective (fderiv ℝ D.state x) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have e : fderiv ℝ D.state x = _ :=
      ((cp.hasFDerivAt.comp x dy).prodMk dv.hasFDerivAt).fderiv
    rw [e] at hv
    have sp : fderiv ℝ (linePosition g) (D.angle x,0) (fderiv ℝ D.angle x v,v.2.2) = 0 :=
      congrArg Prod.fst hv
    have ker := D.line_kernel hh hp u _ sp
    exact two_kernel _ _ (D.phase_jacobian u) v (congrArg Prod.fst ker)
      (congrArg Prod.snd hv) (congrArg Prod.snd ker)
  have dim : Module.finrank ℝ (ℝ × ℝ × Plane) = Module.finrank ℝ (Euclid3 × ℝ) := by
    simp [Euclid3,Plane,Module.finrank_prod]
  have cd := (D.state_smooth hh hp u 1).continuousAt_fderiv (by simp)
  filter_upwards [cd.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds inj)] with y hy
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim
    (f := (fderiv ℝ D.state y).toLinearMap)).mp hy

end PhaseData
end PlasmaLean.Circular.Construction.Flow
