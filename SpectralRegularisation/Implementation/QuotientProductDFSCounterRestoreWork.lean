module

public import SpectralRegularisation.Implementation.QuotientProductDFSEffectsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductDFSCounterRestore
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAQuotientProductDFSProgram NLAQuotientProductDFSCalls NLAQuotientProductDFSCached
open NLAQuotientProductDFSSmallCalls NLAQuotientProductDFSEffects NLAQuotientProductBFSShape

theorem restore_counter (hRoot arenaRoot aRoot bRoot h arena S q source : ℕ)
    (s : MachineState) (hp : s.pc=address 32) (hg : Globals hRoot arenaRoot aRoot bRoot s)
    (hn : NodeData h arena S s) (hs : s.indices 73800=source)
    (hHeader : s.memory (arena+44*2^h)=(q:ℝ)) :
    ∃final,execute dfsProgram (3*q+15) s=some final ∧ final.pc=address 35 ∧
      NodeData h arena S final ∧ final.indices 73106=q ∧
      final.indices 67000=1 ∧ final.indices 67001=coefficientDim h ∧
      final.indices 67002=source ∧ final.indices 67003=arena+20*2^h+2*q*coefficientDim h ∧
      ControlFrame s final := by
 obtain ⟨he,hh⟩:=readCounter_correct {s with pc:=0} rfl
 let v:=callResult 32 33 (readCounter {s with pc:=0})
 have heRead:=execute_call 32 33 readCounterProgram (by decide) rfl s
  (readCounter {s with pc:=0}) hp 1 he hh
 have hvMemory : v.memory=s.memory := by
  change (callResult 32 33 (readCounter {s with pc:=0})).memory=_
  rw [callResult_memory]
  rfl
 have hvIndices : v.indices=s.indices := by
  change (callResult 32 33 (readCounter {s with pc:=0})).indices=_
  rw [callResult_indices]
  rfl
 have hvReals : v.registers=Function.update s.registers 0 (s.memory (s.indices 73120)) := by
  change (callResult 32 33 (readCounter {s with pc:=0})).registers=_
  rw [callResult_reals]
  rfl
 have hvf : ControlFrame s v := by
  refine ⟨hvMemory,?_,fun i _ _=>congrFun hvIndices i,fun i _=>congrFun hvIndices i⟩
  intro i hi
  rw [hvReals]
  simp [show i ≠ 0 from by omega]
 have hvValue : v.registers 0=(q:ℝ) := by
  rw [hvReals]
  simp [hn.shape.headerPtr_eq,hHeader]
 obtain ⟨u,heOrdinal,hup,huq,hum,huIndex,huReal⟩:=
  ordinal_call 33 34 q (by decide) rfl v rfl hvValue
 have huf : ControlFrame v u := ⟨hum,huReal,
  fun i hil _=>huIndex i (by omega),fun i hi=>huIndex i (by omega)⟩
 have hfu:=control_trans s v u hvf huf
 have hgu:=control_globals hRoot arenaRoot aRoot bRoot s u hg hfu
 have hnu : NodeData h arena S u :=
  node_transfer h arena S s u hn (fun i hi=>(huIndex i (by have :=nodeKey_high i hi;omega)).trans (congrFun hvIndices i))
 have huSource : u.indices 73800=source := (huIndex _ (by omega)).trans ((congrFun hvIndices _).trans hs)
 let final:=prepared 34 35 foldAssignments u
 have heFinal:=setup_execution 34 35 foldAssignments (by decide) rfl u hup
 have hff:=prepared_control 34 35 foldAssignments (by simp [PhaseAssignments]) u
 have hData : final.indices 73106=q ∧ final.indices 67000=1 ∧
      final.indices 67001=coefficientDim h ∧ final.indices 67002=source ∧
      final.indices 67003=arena+20*2^h+2*q*coefficientDim h := by
  simpa only [final,prepared_indices] using
   fold_ready hRoot arenaRoot aRoot bRoot h arena S q source u hgu hnu huq huSource
 refine ⟨final,?_,rfl,node_after_fold h arena S 34 35 u hnu,
  hData.1,hData.2.1,hData.2.2.1,hData.2.2.2.1,hData.2.2.2.2,control_trans s u final hfu hff⟩
 have ht : 3*q+15=(1+1)+(3*q+5)+(foldAssignments.length+1) := by
  simp only [foldAssignments,List.length_cons,List.length_nil]
  omega
 rw [ht,execute_add,execute_add,heRead,Option.bind_some,heOrdinal,Option.bind_some]
 exact heFinal

end NLAQuotientProductDFSCounterRestore
