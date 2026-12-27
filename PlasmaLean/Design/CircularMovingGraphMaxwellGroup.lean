/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellGroupDuhamel

/-! # The Fourier Maxwell evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate

abbrev Test := SchwartzMap Space Fiber

def coord (i : Fin 3) : Space := EuclideanSpace.single i 1

def component (i : Fin 3) (φ : Test) : Test :=
  SchwartzMap.postcompCLM (blockL (coord i)).toContinuousLinearMap
    (LineDeriv.lineDerivOp (coord i) φ)

/-- Pair of curls (curl B, -curl E), in physical coordinates. -/
def curls (φ : Test) : Test := component 0 φ + component 1 φ + component 2 φ

theorem component_apply (i : Fin 3) (φ : Test) (x : Space) :
    component i φ x = block (coord i) (lineDeriv ℝ φ x (coord i)) := by
  rw [component,SchwartzMap.postcompCLM_apply,SchwartzMap.lineDerivOp_apply]
  rfl

theorem transform_post (A : Fiber →L[ℂ] Fiber) (φ : Test) (ξ : Space) :
    𝓕 (SchwartzMap.postcompCLM A φ) ξ = A (𝓕 φ ξ) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,Real.fourier_eq,Real.fourier_eq,
    ← A.integral_comp_comm ((Real.fourierIntegral_convergent_iff ξ).mpr φ.integrable)]
  apply integral_congr_ae
  filter_upwards with x
  rw [SchwartzMap.postcompCLM_apply,Circle.smul_def,Circle.smul_def,map_smul]

theorem transform_component (i : Fin 3) (φ : Test) (ξ : Space) :
    𝓕 (component i φ) ξ =
    (2 * (Real.pi:ℂ) * Complex.I) • (ξ i • block (coord i) (𝓕 φ ξ)) := by
  have h : Function.HasTemperateGrowth (fun x : Space => inner ℝ x (coord i)) := by fun_prop
  rw [component,transform_post,SchwartzMap.fourier_lineDerivOp_eq,
    smul_apply, SchwartzMap.smulLeftCLM_apply h,map_smul]
  simp only [coord,EuclideanSpace.inner_single_right,one_mul,conj_trivial,← Complex.coe_smul,map_smul]
  rfl

theorem block_basis (ξ : Space) (v : Fiber) :
    block ξ v = ξ 0 • block (coord 0) v + ξ 1 • block (coord 1) v + ξ 2 • block (coord 2) v := by
  ext j
  fin_cases j <;> simp [block,coord,Complex.real_smul] <;> ring

theorem transform_curls (φ : Test) (ξ : Space) :
    𝓕 (curls φ) ξ = symbol ξ (𝓕 φ ξ) := by
  rw [curls,FourierAdd.fourier_add,FourierAdd.fourier_add]
  change 𝓕 (component 0 φ) ξ + 𝓕 (component 1 φ) ξ + 𝓕 (component 2 φ) ξ = _
  rw [transform_component,transform_component,transform_component,← smul_add,
    ← smul_add,← block_basis]
  rfl

theorem schwartz_graph (φ : Test) : Graph (φ.toLp 2 volume) ((curls φ).toLp 2 volume) := by
  change ∀ᵐ ξ : Space, (𝓕 ((curls φ).toLp 2 volume) : State) ξ =
    symbol ξ ((𝓕 (φ.toLp 2 volume) : State) ξ)
  rw [SchwartzMap.toLp_fourier_eq,SchwartzMap.toLp_fourier_eq]
  filter_upwards [(𝓕 (curls φ)).coeFn_toLp (p:=2) (by norm_num),
    (𝓕 φ).coeFn_toLp (p:=2) (by norm_num)] with ξ a b
  rw [a,b,transform_curls]

theorem weak_schwartz (u : State) {g : ℝ → State} (c : Continuous g) (φ : Test) (t : ℝ) :
    HasDerivAt (fun s => inner ℂ (forced u g s) (φ.toLp 2 volume))
      (inner ℂ (g t) (φ.toLp 2 volume) -
        inner ℂ (forced u g t) ((curls φ).toLp 2 volume)) t :=
  weak u c (schwartz_graph φ) t

/-- Exact work identity, without a spatial derivative of the mild solution. -/
theorem energy_deriv (u : State) {g : ℝ → State} (c : Continuous g) (t : ℝ) :
    HasDerivAt (fun s => ‖forced u g s‖ ^ 2)
      (2 * (inner ℂ (forced u g t) (g t)).re) t := by
  simp only [forced,LinearIsometry.norm_map,pairing]
  let _ := InnerProductSpace.rclikeToReal ℂ State
  have a := (interaction_deriv u c t).norm_sq
  rw [← RCLike.re_to_complex,← real_inner_eq_re_inner]
  exact a

theorem energy (u : State) {g : ℝ → State} (c : Continuous g) (t : ℝ) :
    ‖forced u g t‖ ^ 2 - ‖u‖ ^ 2 =
      ∫ s in (0:ℝ)..t, 2 * (inner ℂ (forced u g s) (g s)).re := by
  have C : Continuous (fun s => 2 * (inner ℂ (forced u g s) (g s)).re) :=
    continuous_const.mul (Complex.continuous_re.comp ((forced_cont u c).inner c))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => energy_deriv u c s)
    (C.intervalIntegrable _ _),initial]

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
