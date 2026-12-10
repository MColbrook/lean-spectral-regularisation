module

public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork
public import SpectralRegularisation.Implementation.RootAssemblyQRDenseBankGeometryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open DeterministicSpectralRegularisation

def bankPointer (tri:Bool):ℕ:=if tri then 178111 else 178110
def stagingPointer (tri:Bool):ℕ:=if tri then 109 else 107
def copyCount (tri:Bool) (s:MachineState):ℕ:=if tri then s.indices 178101+1 else s.indices 178100
def targetColumn (tri:Bool) (s:MachineState):ℕ:=denseStart (s.indices (bankPointer tri)) (s.indices 178100) (s.indices 178101)

def bankCopySetup (tri:Bool):Program:=[.indexLiteral 94 0 1,.indexLiteral 93 1 2,
  .indexAdd 92 (if tri then 178101 else 178100) (if tri then 93 else 94) 3,.indexAdd 0 92 92 4,
  .indexMul 92 178101 178100 5,.indexAdd 92 92 92 6,.indexAdd 16 (bankPointer tri) 92 7,.indexAdd 15 (stagingPointer tri) 94 8,.halt]

theorem bank_copy_setup (tri:Bool) (s:MachineState) (pc:s.pc=0):
    ∃ a:MachineState,execute (bankCopySetup tri) 8 s=some a ∧ Halted (bankCopySetup tri) a ∧
      a.indices 0=2*copyCount tri s ∧ a.indices 15=s.indices (stagingPointer tri) ∧ a.indices 16=targetColumn tri s ∧
      a.memory=s.memory ∧ a.registers=s.registers ∧ a.indices 31=s.indices 31 ∧
      (∀ (i : ℕ), 95 ≤ i → a.indices i=s.indices i):=by
  cases tri <;> simp only [bankCopySetup,execute,step,pc,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.bind_some,Function.update_self] <;>
    simp [bankPointer,stagingPointer,targetColumn,copyCount,denseStart,Halted,two_mul,Function.update_apply] <;> intro i hi <;> simp [show i≠15 by omega,show i≠16 by omega,show i≠92 by omega,show i≠0 by omega,show i≠93 by omega,show i≠94 by omega]
end NLARootMixedQR
end
