/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltData

/-! # Polynomial heat profiles on a meridian -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

/-- Smooth functions of time with polynomial dependence on the meridian
coordinate. The transverse velocity itself is factored out. -/
inductive Poly : (ℝ → ℝ → ℝ) → Prop
  | mono {c : ℝ → ℝ} (h : ContDiff ℝ ∞ c) (n : ℕ) :
      Poly (fun t z => c t * z^n)
  | add {f g} (a : Poly f) (b : Poly g) : Poly (fun t z => f t z + g t z)

def dt (f : ℝ → ℝ → ℝ) (t z : ℝ) := deriv (fun s => f s z) t
def dz (f : ℝ → ℝ → ℝ) (t z : ℝ) := deriv (f t) z

variable {f g : ℝ → ℝ → ℝ}

theorem Poly.smooth (h : Poly f) : ContDiff ℝ ∞ (Function.uncurry f) := by
  induction h with
  | mono h n => exact (h.comp contDiff_fst).mul (contDiff_snd.pow n)
  | add _ _ p q => exact p.add q

theorem Poly.space (h : Poly f) (t : ℝ) : ContDiff ℝ ∞ (f t) :=
  h.smooth.comp (f := fun z : ℝ => (t,z)) (contDiff_const.prodMk contDiff_id)

theorem Poly.time (h : Poly f) (z : ℝ) : ContDiff ℝ ∞ (fun t => f t z) :=
  h.smooth.comp (f := fun t : ℝ => (t,z)) (contDiff_id.prodMk contDiff_const)

theorem Poly.spaceDeriv (h : Poly f) (t z : ℝ) :
    HasDerivAt (f t) (dz f t z) z :=
  ((h.space t).differentiable (by simp) z).hasDerivAt

theorem Poly.timeDeriv (h : Poly f) (t z : ℝ) :
    HasDerivAt (fun s => f s z) (dt f t z) t :=
  ((h.time z).differentiable (by simp) t).hasDerivAt

theorem dt_add (a : Poly f) (b : Poly g) :
    dt (fun t z => f t z + g t z) = fun t z => dt f t z + dt g t z := by
  funext t z
  exact ((a.timeDeriv t z).add (b.timeDeriv t z)).deriv

theorem dz_add (a : Poly f) (b : Poly g) :
    dz (fun t z => f t z + g t z) = fun t z => dz f t z + dz g t z := by
  funext t z
  exact ((a.spaceDeriv t z).add (b.spaceDeriv t z)).deriv

theorem dt_mono {c : ℝ → ℝ} (a : ContDiff ℝ ∞ c) (n : ℕ) :
    dt (fun t z => c t * z^n) = fun t z => deriv c t * z^n := by
  funext t z
  exact (((a.differentiable (by simp) t).hasDerivAt).mul_const (z^n)).deriv

theorem dz_mono (c : ℝ → ℝ) (n : ℕ) :
    dz (fun t z => c t * z^n) = fun t z => (c t * n) * z^(n-1) := by
  funext t z
  unfold dz
  rw [((hasDerivAt_pow n z).const_mul (c t)).deriv]
  ring

theorem Poly.t (a : Poly f) : Poly (dt f) := by
  induction a with
  | mono h n => rw [dt_mono h]; exact .mono (contDiff_infty_iff_deriv.mp h).2 _
  | add a b i j => rw [dt_add a b]; exact .add i j

theorem Poly.z (a : Poly f) : Poly (dz f) := by
  induction a with
  | mono h n => rw [dz_mono]; exact .mono (h.mul contDiff_const) _
  | add a b i j => rw [dz_add a b]; exact .add i j

theorem Poly.commute (a : Poly f) : dt (dz f) = dz (dt f) := by
  induction a with
  | @mono c h n =>
    rw [dz_mono,dt_mono (h.mul contDiff_const),dt_mono h,dz_mono]
    funext t z
    rw [(((h.differentiable (by simp) t).hasDerivAt).mul_const (n:ℝ)).deriv]
  | add a b i j => rw [dz_add a b,dt_add a.z b.z,dt_add a b,dz_add a.t b.t,i,j]

theorem Poly.timesZ (a : Poly f) : Poly (fun t z => z * f t z) := by
  induction a with
  | @mono c h n =>
    convert Poly.mono h (n+1) using 1
    funext t z
    rw [pow_succ]
    ring
  | add _ _ i j => simp only [mul_add]; exact .add i j

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
