module

public import SpectralRegularisation.Implementation.QuotientProductDFSExecutionWork
public import SpectralRegularisation.Implementation.QuotientProductDFSRuntimeWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductDFSRoot
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAQuotientProductDFSProgram NLAQuotientProductDFSCalls
open NLAQuotientProductDFSCached NLAQuotientProductDFSData
open NLAQuotientProductDFSClock NLAQuotientProductDFSRuntime

structure Result (h arena a b : ℕ) (initial final : MachineState) : Prop where
 metadata : final.indices 0=2*2^h ∧ final.indices 15=arena ∧
  final.indices 16=arena+512*2^h ∧ final.indices 17=arena+512*2^h ∧
  final.indices 18=arena+512*2^h
 values : ∀i,i<2*2^h → NLAPolynomialDegree.readComplex final.memory arena i=
  (nodeProduct h a b initial.memory).coeff i
 memoryFrame : ∀x,x<arena ∨ arena+512*2^h ≤ x → final.memory x=initial.memory x
 indexFrame : ∀i,74000 ≤ i → final.indices i=initial.indices i
 realFrame : ∀i,32 ≤ i → final.registers i=initial.registers i

theorem dfsProgram_correct (h arena a b : ℕ) (s : MachineState)
    (hp : s.pc=0) (hh : s.indices 73100=h) (ha : s.indices 73102=arena)
    (hleft : s.indices 73104=a) (hright : s.indices 73105=b)
    (hA : a+2*2^h ≤ arena) (hB : b+2*2^h ≤ arena) :
    ∃ticks final,execute dfsProgram ticks s=some final ∧ Halted dfsProgram final ∧
      Result h arena a b s final ∧
      ticks ≤ (6*localConstant+32)*2^h*(h+1)^3 := by
 obtain ⟨u,heu,hup,hgu,huh,hua,hul,hur,huS,hum,hure,hui⟩ :=
  NLAQuotientProductDFSEntry.root_initialization h arena a b s hp hh ha hleft hright
 obtain ⟨tn,f,hef,hfp,hr,htn⟩ :=
  NLAQuotientProductDFSExecution.node_execution h arena a b h arena 1 a b u hup hgu
   huh hua huS hul hur (by decide) (NLAQuotientProductDFSLayout.initial_stack_bound h) hA hB
 have hgf : Globals h arena a b f :=
  globals_transfer h arena a b u f hgu hr.globalFrame
 let start : MachineState:={f with pc:=address 38}
 have hguard:=branch_execution 25 73103 73092 (address 38) (address 26)
  (by decide) rfl f hfp
 have heStart : execute dfsProgram 1 f=some start := by
  simpa only [hr.node.stack_eq,hgf.two_eq,ite_eq_left (by decide : (1:ℕ)<2)] using hguard
 let final:=prepared 38 39 returnAssignments start
 have heFinal:=setup_execution 38 39 returnAssignments (by decide) rfl start rfl
 have hm : final.memory=f.memory:=prepared_memory 38 39 returnAssignments start
 have hre : final.registers=f.registers:=prepared_reals 38 39 returnAssignments start
 have hidx : final.indices=(run returnAssignments start).indices :=
  prepared_indices 38 39 returnAssignments start
 have hdata : final.indices 0=2*2^h ∧ final.indices 15=arena ∧
     final.indices 16=arena+512*2^h ∧ final.indices 17=arena+512*2^h ∧
     final.indices 18=arena+512*2^h := by
  rw [hidx]
  simp [returnAssignments,run,applyAssignment,value,destination,start,
   hr.node.shape.count_eq,hr.node.shape.arena_eq,hgf.zero_eq,hgf.two_eq,hgf.twiceSpace_eq]
  constructor <;> ring
 have hiFinal : ∀i,74000 ≤ i → final.indices i=f.indices i := by
  intro i hii
  rw [hidx]
  exact phase_high_frame returnAssignments (by simp [PhaseAssignments]) start i hii
 have he1:=NLAScalarTrialSelector.execute_trans dfsProgram 12 tn s u f heu hef
 have he2:=NLAScalarTrialSelector.execute_trans dfsProgram (12+tn) 1 s f start he1 heStart
 have he3:=NLAScalarTrialSelector.execute_trans dfsProgram (12+tn+1)
  (returnAssignments.length+1) s start final he2 heFinal
 refine ⟨12+tn+1+(returnAssignments.length+1),final,he3,program_halted final rfl,?_,?_⟩
 · refine ⟨hdata,?_,?_,?_,?_⟩
   · intro i hii
     rw [hm]
     simpa only [hum] using hr.values i hii
   · intro x hx
     exact (congrFun hm x).trans ((hr.memoryFrame x hx).trans (congrFun hum x))
   · intro i hii
     exact (hiFinal i hii).trans ((hr.indexFrame i hii).trans (hui i hii))
   · intro i hii
     exact (congrFun hre i).trans ((hr.realFrame i hii).trans (congrFun hure i))
 · have ht : 12+tn+1+(returnAssignments.length+1)=tn+20 := by
    simp [returnAssignments]
    omega
   rw [ht]
   exact (Nat.add_le_add_right htn 20).trans (rootClock_bound h)

end NLAQuotientProductDFSRoot
