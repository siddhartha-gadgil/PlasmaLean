/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCellSlope
public import PlasmaLean.Design.CircularMovingGraphRelColumnUntouchedSide

/-! # From a six-species inventory to one continuous radial cell -/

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

variable {a : Preparation} {c N t : ℝ} {z : Zone a c N}

open Kernel.Local.Reaction Pulse.Exterior

namespace Inventory

variable (p : Inventory z)

def profile : Pulse.Exterior.Profile := fun i y => N * (p i).f y.1 y.2

theorem smooth (i : Fin 6) : ContDiff ℝ 1 (p.profile i) :=
  contDiff_const.mul (p i).smooth

theorem compact (i : Fin 6) : HasCompactSupport (p.profile i) :=
  (p i).compact.mul_left

theorem radial : Radial p.profile :=
  fun i t x y h => congrArg (N * ·) ((p i).radial t x y h)

theorem joint : Continuous (Function.uncurry (value p.profile)) := by
  rw [continuous_iff_continuousAt]
  intro y
  have c := (p.smooth y.2.1).continuous.comp (continuous_fst.prodMk
    (continuous_snd.comp continuous_snd) : Continuous (fun z : ℝ × Species.Momentum => (z.1,z.2.2)))
  refine c.continuousAt.congr (((continuous_fst.comp continuous_snd).continuousAt.eventually
    (isOpen_discrete {_} |>.mem_nhds rfl)).mono fun x e => ?_)
  change p.profile y.2.1 (x.1,x.2.2) = p.profile x.2.1 (x.1,x.2.2)
  rw [show x.2.1 = y.2.1 from e]

theorem bounded_support : ∃ K : Set Species.Momentum, IsCompact K ∧
    ∀ s y, y ∉ K → value p.profile s y = 0 := by
  refine ⟨_,isCompact_univ.prod ((isCompact_iUnion fun i => (p.compact i).isCompact).image
    continuous_snd),?_⟩
  intro s y h
  exact not_ne_iff.mp fun u => h ⟨mem_univ _,(s,y.2),mem_iUnion.mpr
    ⟨y.1,subset_tsupport _ u⟩,rfl⟩

theorem integrable (s : ℝ) : Integrable (value p.profile s) Species.μ := by
  obtain ⟨_,k,v⟩ := p.bounded_support
  have c : Continuous (value p.profile s) :=
    p.joint.comp (continuous_const.prodMk continuous_id)
  exact c.integrable_of_hasCompactSupport (HasCompactSupport.intro k (v s))

def cell (s : ℝ) : Cell := (p.integrable s).toL1 _

theorem cell_ae (s : ℝ) : ⇑(p.cell s) =ᵐ[Species.μ] value p.profile s :=
  Integrable.coeFn_toL1 _

theorem slot (s : ℝ) (i : Fin 6) :
    (fun x => p.cell s (i,x)) =ᵐ[volume] fun x => N * (p i).f s x :=
  species_ae (p.cell_ae s) i

theorem test (h : t ∈ Icc 0 10) (i : Fin 6) (g : Space → ℝ) (m : Measurable g) :
    (∫ x, p.cell t (i,x) * g x) = N * ∫ x, g x ∂speciesLaw z i t := by
  rw [← (p i).eval t h g m,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [p.slot t i] with x hx
  rw [hx,mul_assoc]

theorem continuous : Continuous p.cell := by
  obtain ⟨K,k,v⟩ := p.bounded_support
  rw [continuous_iff_continuousAt]
  intro s
  let F (r : ℝ) (y : Species.Momentum) := ‖value p.profile r y - value p.profile s y‖
  have f : Continuous (Function.uncurry F) :=
    (p.joint.sub (p.joint.comp (continuous_const.prodMk continuous_snd))).norm
  have e (r : ℝ) : ‖p.cell r - p.cell s‖ = ∫ y in K, F r y ∂Species.μ := by
    rw [L1.norm_eq_integral_norm,setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy =>
      by simp only [F,v _ y hy,sub_zero,norm_zero])]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (p.cell r) (p.cell s),p.cell_ae r,p.cell_ae s] with y d i j
    rw [d,Pi.sub_apply,i,j]
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [e]
  have q := (continuous_parametric_integral_of_continuous (μ:=Species.μ) f k).tendsto s
  simpa only [← e,sub_self,norm_zero] using q


end Inventory

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
