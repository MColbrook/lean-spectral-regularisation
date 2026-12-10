module

public import SpectralRegularisation.Implementation.RootBatchInstallTriangularDescriptorWork
public import SpectralRegularisation.Implementation.RootBatchAccumulatedTriangularBlockWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANodewiseQuotient

def installAndAccumulate := sequenceProgram installR accumulateTriangular

theorem coordinate_amplitude {N b : ℕ} (n2 : 2≤N) (v z : ℂ)
    (err : ‖v-z‖≤1/(1000000*(N:ℝ)^12)) (cap : ‖z‖≤2*groupScale b) :
    ‖v‖≤16*(N:ℝ)*groupScale b := by
  have nr : (2:ℝ)≤N:=by exact_mod_cast n2
  have p : (1:ℝ)≤(N:ℝ)^12:=one_le_pow₀ (by linarith)
  have e : 1/(1000000*(N:ℝ)^12)≤1:=by
    apply (div_le_iff₀ (by positivity)).2;nlinarith only [p]
  have t : 1≤groupScale b:=by unfold groupScale;exact_mod_cast Nat.one_le_pow b 2 (by decide)
  have tri:=norm_add_le (v-z) z
  rw [sub_add_cancel] at tri
  have mult:=mul_le_mul_of_nonneg_right nr (show 0≤groupScale b by linarith)
  nlinarith only [mul_one (groupScale b),tri,t,err,e,cap,mult]

theorem installed_accumulation {N b rows w : ℕ} {mat : Bool→ℕ→ℕ→ℝ}
    (a : MachineState) (pc : a.pc=0) (r : ResidentR a N b rows w mat)
    (span : a.indices 132790+2*w≤a.indices 31) (sumSpan : a.indices 132797+2*rows≤a.indices 31)
    (y : ℕ→ℂ) (input : ∀ j<w,‖complexWord a.memory (a.indices 132790+2*j)-y j‖≤1/(1000000*(N:ℝ)^12))
    (bound : ∀ j<w,‖y j‖≤2*groupScale b) :
    ∃ t f,execute installAndAccumulate t a=some f ∧ Halted installAndAccumulate f ∧
      t≤4*(w*(7*(26*b)+37)+rows*(7*(26*b)+27)+34)+47*rows+27 ∧
      (∀ i<rows,‖complexWord f.memory (a.indices 132797+2*i)-
        (complexWord a.memory (a.indices 132797+2*i)+4*referenceDot mat y w i)‖≤1/(100000*(N:ℝ)^10)) ∧
      (∀ x,x<a.indices 31 → (x<a.indices 132797 ∨ a.indices 132797+2*rows≤x) → f.memory x=a.memory x) := by
  obtain ⟨setup,hs⟩:=install_r_execute a pc
  let c:={installedR a with pc:=0}
  have cur:=install_r_scene a r span (fun j hj=>coordinate_amplitude r.positive _ _ (input j hj) (bound j hj))
  have precision : GroupPrecision c N b rows w:={cur.parameters with}
  have scene : ComplexGroup c N b rows w mat:={cur with parameters:=precision}
  obtain ⟨_,_,_,_,_,zero,one,top,mem,gain⟩:=installed_r_values a
  have dest : c.indices 132797=a.indices 132797:=by
    simp [c,installedR,relocateState,activeRWords,installRArgs,NLANaturalIndexCode.run,NLANaturalIndexCode.applyAssignment,NLANaturalIndexCode.destination,NLANaturalIndexCode.value]
  have front : c.indices 31=a.indices 31:=top
  have memo : c.memory=a.memory:=mem
  have inp (j : ℕ) (hj : j<w) : ‖splitInput c j-y j‖≤1/(1000000*(N:ℝ)^12):=by
    change ‖splitInput (installedR a) j-_‖≤_;rw [installed_r_input];exact input j hj
  obtain ⟨t,f,go,hh,delay,vals,old⟩:=accumulated_triangular_block c rfl scene zero one gain r.positive y inp
    (by rw [dest,front];exact sumSpan)
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ setup hs go,halted_sequence _ _ _ hh,by omega,?_,?_⟩
  · intro i hi;simpa only [dest,memo,relocateState] using vals i hi
  · intro x hx hx';exact (old x (front ▸ hx) (dest ▸ hx')).trans (congrFun memo x)
end NLARootBatch.Packed
end
