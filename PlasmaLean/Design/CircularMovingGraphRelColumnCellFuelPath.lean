/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCellFuel

/-! # Smooth radial densities of deuterium and tritium in physical momentum -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species
open scoped NNReal ENNReal
open Rel.Kernel Rel.Kernel.Local

open PlasmaLean.Circular.Construction.Flow.Persist.Burn
namespace Column

namespace Fuel

variable {θ q m : ℝ} {k : Space × Space → ℝ} {u v : ℝ → Space → ℝ}
    (ht : θ ∈ Icc 15 15.01)

def draw (d : Depletion (law ht) (law ht) q 10 k u v)
    (sk : ContDiff ℝ 1 k) (pk : HasCompactSupport k)
    (rk : ∀ e : Space ≃ₗᵢ[ℝ] Space, ∀ x y, k (e x,e y) = k (x,y))
    (rv : ∀ s ∈ Icc (0:ℝ) 10, ∀ e : Space ≃ₗᵢ[ℝ] Space, ∀ x, v s (e x) = v s x) :
    PacketPath 10 (fun t => Rel.Kernel.survivors ht (u t)) where
  f t x := thermalTime t * (Species.Packet.fuel ht).f x * fraction (law ht) q k v t x
  smooth := ((thermalTime_smooth.comp contDiff_fst).mul
    ((packet_smooth ht).comp contDiff_snd)).mul (fraction_smooth d sk pk)
  compact := by
    apply HasCompactSupport.intro (thermalTime_compact.prod (Species.Packet.fuel ht).k)
    rintro ⟨t,x⟩ h
    change thermalTime t * (Species.Packet.fuel ht).f x * _ = 0
    by_contra n
    exact h ⟨subset_tsupport _ (left_ne_zero_of_mul (left_ne_zero_of_mul n)),
      subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul n))⟩
  radial t x y h := by
    rw [packet_radial ht h,fraction_radial ht rk rv t h]
  nonneg t h x := by
    rw [(thermalTime_one h).eq_of_nhds,one_mul,fraction_eq d sk.continuous h]
    exact mul_nonneg ((Species.Packet.fuel ht).p x) ((d.du t h).2 _)
  eval t h g mg := by
    simp_rw [(thermalTime_one h).eq_of_nhds,one_mul,fraction_eq d sk.continuous h]
    exact packet_eval ht (d.du t h).1 (d.du t h).2 mg

def physical (pm : 0 < m) (hm : 0 < restEnergy m)
    (p : PacketPath 10 (fun t => Rel.Kernel.survivors ht (u t))) :
    PacketPath 10 (survivorLaw ht m u) := by
  have pt := (by norm_num : (0:ℝ) < 15).trans_le ht.1
  let r := restEnergy m * ((299792458:ℝ)⁻¹ * (√(m/θ))⁻¹)
  have e : survivorLaw ht m u = fun t =>
      (Rel.Kernel.survivors ht (u t)).map (fun x => r • x) := by
    have eq : fuelMomentum m θ = fun x => r • x := by
      funext x
      simp only [fuelMomentum,scaled,smul_smul,r]
    funext t
    simp only [survivorLaw,eq]
  rw [e]
  exact p.expand (r:=r) (by unfold r; positivity)

include ht in
theorem kernel_compact (c : ℝ) : HasCompactSupport (kernel c θ) := by
  have off (x : Space) (h : x ∉ closedBall 0 4) : window (energyAt θ x) = 0 := by
    rw [mem_closedBall_zero_iff,not_le] at h
    apply window_off
    unfold energyAt
    nlinarith [ht.1,mul_le_mul_of_nonneg_right ht.1 (sq_nonneg ‖x‖)]
  apply HasCompactSupport.intro ((isCompact_closedBall 0 4).prod (isCompact_closedBall 0 4))
  intro p h
  by_cases hx : p.1 ∈ closedBall 0 4
  · have hy : p.2 ∉ closedBall 0 4 := fun hy => h ⟨hx,hy⟩
    rw [kernel,off _ hy,mul_zero,zero_mul]
  rw [kernel,off _ hx,zero_mul,zero_mul]

end Fuel

variable {a : Preparation} {c N : ℝ} (z : Zone a c N)

/-- The true deuterium survival law across the pulse in physical momentum. -/
def deuteronPath : PacketPath 10 z.deuterons :=
  Fuel.physical a.ht (m:=Bosch.D) (by norm_num [Bosch.D]) Collision.positive.1
    (Fuel.draw a.ht z.d ((kernel_smooth c _).of_le (by simp)) (Fuel.kernel_compact a.ht c)
      (fun e x y => kernel_rotate e c _ (x,y))
      (fun _ h e => (survivor_rotate a.ht z.d h e).2))

/-- The true tritium survival law, with the transposed incident kernel. -/
def tritonPath : PacketPath 10 z.tritons :=
  Fuel.physical a.ht (m:=Bosch.Tm) (by norm_num [Bosch.Tm]) Collision.positive.2.1
    (Fuel.draw a.ht z.d.flip
      (((kernel_smooth c _).of_le (by simp)).comp (contDiff_snd.prodMk contDiff_fst))
      ((Fuel.kernel_compact a.ht c).comp_homeomorph (Homeomorph.prodComm _ _))
      (fun e x y => kernel_rotate e c _ (y,x))
      (fun _ h e => (survivor_rotate a.ht z.d h e).1))

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
