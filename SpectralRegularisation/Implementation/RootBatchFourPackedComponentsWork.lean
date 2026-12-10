module

public import SpectralRegularisation.Implementation.RootBatchMeasuredComplexChainWork
public import SpectralRegularisation.Implementation.RootBatchMeasuredFarComponentWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation

def fourCalls : List (Bool×Bool) := [(false,false),(true,true),(false,true),(true,false)]
def componentValue (s : MachineState) (w : ℕ) (mat : Bool→ℕ→ℕ→ℝ) (i : ℕ) : Fin 4→ℝ :=
  ![realGroupSum s w mat (false,false) i,realGroupSum s w mat (true,true) i,
    realGroupSum s w mat (false,true) i,realGroupSum s w mat (true,false) i]
def trueComplexProduct (s : MachineState) (w : ℕ) (mat : Bool→ℕ→ℕ→ℝ) (i : ℕ) : ℂ :=
  ∑ j∈Finset.range w,(⟨mat false i j,mat true i j⟩:ℂ)*(⟨rawComponent s false j,rawComponent s true j⟩:ℂ)

theorem components_eq_complex (s : MachineState) (w : ℕ) (mat : Bool→ℕ→ℕ→ℝ) (i : ℕ) :
    (((componentValue s w mat i 0-componentValue s w mat i 1:ℝ):ℂ)+
      ((componentValue s w mat i 2+componentValue s w mat i 3:ℝ):ℂ)*Complex.I)=trueComplexProduct s w mat i := by
  apply Complex.ext <;> simp [componentValue,realGroupSum,trueComplexProduct,Complex.mul_re,Complex.mul_im,
    Finset.sum_sub_distrib,Finset.sum_add_distrib]

theorem four_complex_components {N b rows w : ℕ} {mat : Bool→ℕ→ℕ→ℝ}
    (a : MachineState) (pc : a.pc=0) (scene : ComplexGroup a N b rows w mat) :
    ∃ t f,execute (componentChain fourCalls) t a=some f ∧ Halted (componentChain fourCalls) f ∧
      t≤4*(w*(7*(26*b)+37)+rows*(7*(26*b)+27)+34) ∧ f.indices 31=a.indices 31+4*(w+rows) ∧
      GroupFrame a f ∧ ∀ (k : Fin 4) (i : ℕ),i<rows →
        |f.memory (a.indices 31+k.val*(w+rows)+w+i)-componentValue a w mat i k|≤rowTolerance N b := by
  obtain ⟨t,f,run,h,clock,front,frame,words⟩:=component_chain fourCalls a pc scene
  refine ⟨t,f,run,h,clock,front,frame,?_⟩
  intro k i hi
  rw [abs_sub_comm]
  have eq : componentValue a w mat i k=realGroupSum a w mat (fourCalls.get k) i:=by fin_cases k <;> rfl
  rw [eq];exact words k i hi
end NLARootBatch.Packed
end
