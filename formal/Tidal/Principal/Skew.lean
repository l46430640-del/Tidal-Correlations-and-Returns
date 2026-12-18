import Tidal.Principal.Cayley

open Set Filter Topology Real
namespace Tidal.Principal
noncomputable section
open Tidal.Frame Axis Particle Tides Spectral Optics
open scoped Matrix Classical

open Boost

def lorentz (E : Mat) := √((1+power E)/4)

def observer (E : Mat) : Velocity :=
  let B := gram E
  let t := 2*lorentz E
  ⟨lorentz E,(B 2 1).im/t,(B 0 2).im/t,(B 1 0).im/t⟩

theorem square (E : Mat) : 0 < (observer E).G ∧
    (observer E).G^2 = (1+power E)/4 := by
  have hp : 0 ≤ power E :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hk : 0 < (1+power E)/4 := by positivity
  exact ⟨sqrt_pos_of_pos hk,sq_sqrt hk.le⟩

theorem total (E : Mat) : 1+(gram E).trace = 4*((observer E).G:ℂ)^2 := by
  rw [gram,trace_power,← Complex.ofReal_pow,(square E).2]
  push_cast
  ring

theorem self_adjoint (v : Velocity) : (matrix v)ᴴ = matrix v := by
  ext i j
  apply Complex.ext
  · simp [Boost.matrix,eq_comm]
    ring
  · fin_cases i <;> fin_cases j <;> simp [Boost.matrix,cross]

theorem skew (E : Mat) :
    gram E-(gram E)ᵀ = (2*((observer E).G:ℂ)) • (matrix (observer E)-(matrix (observer E))ᵀ) := by
  have hz : 0 < lorentz E := (square E).1
  have hh (i j) : star (gram E i j) = gram E j i :=
    congrArg (fun m => m j i) (hermitian E)
  have hi (i j) : (gram E j i).im = -(gram E i j).im := by
    rw [← hh]
    rfl
  have hr (i j) : (gram E j i).re = (gram E i j).re := by
    rw [← hh]
    rfl
  ext i j
  apply Complex.ext
  · simp [Boost.matrix,eq_comm,hr i j]
    right
    ring
  · fin_cases i <;> fin_cases j <;>
      simp [Boost.matrix,cross,observer,hi 2 1,hi 0 2,hi 1 0] <;>
      field_simp

theorem reconstruction {E : Mat} (h : Eᵀ*E = 1) :
    let O := matrix (observer E)
    let D := O-Oᵀ
    gram E = 1 + ((observer E).G:ℂ) • D + (1/2:ℂ) • (D*D) := by
  intro O D
  let t : ℂ := (observer E).G
  have hp : t ≠ 0 := Complex.ofReal_ne_zero.mpr (square E).1.ne'
  obtain ⟨ho,hd⟩ := special h
  have hc := cayley ho hd
  rw [total,skew,Matrix.smul_mul,Matrix.mul_smul,smul_smul,show (2*t)*(2*t) = 4*t^2 by ring] at hc
  have hw : D*D = gram E+(gram E)ᵀ-1-1 :=
    smul_right_injective (Mat) (show 4*t^2 ≠ 0 by exact mul_ne_zero (by norm_num) (pow_ne_zero _ hp)) hc
  calc
    _ = 1 + (1/2:ℂ) • (gram E-(gram E)ᵀ) + (1/2:ℂ) • (D*D) := by rw [hw]; module
    _ = _ := by rw [skew]; unfold D O; module

end
end Tidal.Principal
