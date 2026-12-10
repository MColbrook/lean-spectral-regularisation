module

public import SpectralRegularisation.Implementation.QuotientProductDFSLoopWork
public import SpectralRegularisation.Implementation.QuotientProductDFSFinishWork
public import SpectralRegularisation.Implementation.QuotientProductDFSNodeGlueWork
public import SpectralRegularisation.Implementation.QuotientProductDFSClockWork
public import SpectralRegularisation.Implementation.QuotientProductDFSBaseWork
public import SpectralRegularisation.Implementation.QuotientProductDFSLayoutWork

@[expose] public section

/-! Actual recursive ordinary product with a fixed finite program.
The child execution hypothesis is discharged here by strict exponent descent.
No product table, execution trace or recursive callback is a runtime input. -/
noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductDFSExecution
open DeterministicSpectralRegularisation
open NLAQuotientProductDFSProgram NLAQuotientProductDFSCalls
open NLAQuotientProductDFSCached NLAQuotientProductDFSData
open NLAQuotientProductBFSShape NLAQuotientProductDFSClock
open NLAQuotientProductDFSNodeGlue NLAQuotientProductDFSInvariant

theorem node_execution (hRoot arenaRoot aRoot bRoot h arena S a b : ℕ)
    (s : MachineState) (hp : s.pc=address 1)
    (hg : Globals hRoot arenaRoot aRoot bRoot s)
    (hh : s.indices 73100=h) (ha : s.indices 73102=arena)
    (hs : s.indices 73103=S) (hleft : s.indices 73104=a) (hright : s.indices 73105=b)
    (hS : 1 ≤ S) (hstack : (S+1)*2^(depth h) ≤ 2*(hRoot+1))
    (hA : a+2*2^h ≤ arena) (hB : b+2*2^h ≤ arena) :
    ∃ticks final,execute dfsProgram ticks s=some final ∧ final.pc=address 25 ∧
      NodeResult h arena a b S s final ∧ ticks ≤ nodeBudget hRoot h := by
 induction h using Nat.strong_induction_on generalizing arena S a b s with
 | h h ih =>
  obtain ⟨u,heu,hup,hgu,hnu,hul,hur,hum,hure,hui⟩ :=
   NLAQuotientProductDFSEntry.node_entry hRoot arenaRoot aRoot bRoot
    h arena S a b s hp hg hh ha hs hleft hright
  have hug := entry_global_frame h arena s u hp hh ha heu
  have heGuard := branch_execution 2 73100 73093 (address 3) (address 5)
   (by decide) rfl u hup
  by_cases hsmall : h ≤ 5
  · let start : MachineState:={u with pc:=address 3}
    have heStart : execute dfsProgram 1 u=some start := by
     simpa only [hnu.shape.exponent_eq,hgu.six_eq,ite_eq_left (by omega : h<6)] using heGuard
    have hgn : Globals hRoot arenaRoot aRoot bRoot start :=
     globals_transfer hRoot arenaRoot aRoot bRoot u start hgu (fun _ _ _=>rfl)
    have hnn : NodeData h arena S start :=
     node_transfer h arena S u start hnu (fun _ _=>rfl)
    obtain ⟨tb,final,heb,hfp,hres,hbTime⟩ :=
     NLAQuotientProductDFSBase.base_node hRoot arenaRoot aRoot bRoot
      h arena S a b start rfl hgn hnn hsmall hul hur hA hB
    have hrFinal : NodeResult h arena a b S s final :=
     nodeResult_rebase h arena a b S s start final hres hum hug hui
      (fun i _=>congrFun hure i)
    have he1:=NLAScalarTrialSelector.execute_trans dfsProgram
     (NLAQuotientProductShapeRoot.shapeClock h+1) 1 s u start heu heStart
    have he2:=NLAScalarTrialSelector.execute_trans dfsProgram
     (NLAQuotientProductShapeRoot.shapeClock h+1+1) tb s start final he1 heb
    refine ⟨NLAQuotientProductShapeRoot.shapeClock h+1+1+tb,final,he2,hfp,hrFinal,?_⟩
    calc
     _ ≤ NLAQuotientProductShapeRoot.shapeClock h+2+
         (NLAQuotientProductBaseRoot.baseConstant+7)*2^h := by omega
     _ ≤ localConstant*2^h*(h+1) := base_tick_bound h
     _ = nodeBudget hRoot h := by
      rw [nodeBudget_base hRoot h hsmall,workClock_base h hsmall]
  · have hactive : 6 ≤ h := by omega
    let start : MachineState:={u with pc:=address 5}
    have heStart : execute dfsProgram 1 u=some start := by
     simpa only [hnu.shape.exponent_eq,hgu.six_eq,
       ite_eq_right (by omega : ¬h<6)] using heGuard
    have hgn : Globals hRoot arenaRoot aRoot bRoot start :=
     globals_transfer hRoot arenaRoot aRoot bRoot u start hgu (fun _ _ _=>rfl)
    have hnn : NodeData h arena S start :=
     node_transfer h arena S u start hnu (fun _ _=>rfl)
    obtain ⟨tp,basis,hep,hbp,hSpectra,hpTime⟩ :=
     NLAQuotientProductDFSPreparedSpectra.prepare_spectra hRoot arenaRoot aRoot bRoot
      h arena S a b start rfl hgn hnn hul hur hA hB
    have hgb : Globals hRoot arenaRoot aRoot bRoot basis :=
     globals_transfer hRoot arenaRoot aRoot bRoot start basis hgn hSpectra.globalFrame
    have hInvariant0:=initial_invariant h arena a b S start basis hSpectra
    let B:=nodeBudget hRoot (nextExponent h)
    have hChild : ∀q,q<transformLength h → ∀v : MachineState, v.pc=address 1 →
        Globals hRoot arenaRoot aRoot bRoot v →
        v.indices 73100=nextExponent h → v.indices 73102=arena+256*2^h →
        v.indices 73103=2*S+h%2 →
        v.indices 73104=arena+4*2^h+2*q*coefficientDim h →
        v.indices 73105=arena+12*2^h+2*q*coefficientDim h →
        ∃ticks z,execute dfsProgram ticks v=some z ∧ z.pc=address 25 ∧
          NodeResult (nextExponent h) (arena+256*2^h)
            (arena+4*2^h+2*q*coefficientDim h)
            (arena+12*2^h+2*q*coefficientDim h) (2*S+h%2) v z ∧ ticks ≤ B := by
     intro q hq v hvpc hgv hvh hva hvS hvl hvr
     have hrows:=NLAQuotientProductDFSLayout.source_rows_before_child h arena q hq
     have hsepL : arena+4*2^h+2*q*coefficientDim h+
         2*2^(nextExponent h) ≤ arena+256*2^h := by
      simpa only [NLAQuotientProductDFSLayout.leftBase,NLAQuotientProductDFSLayout.childArena,
        coefficientDim_eq,Nat.mul_assoc] using hrows.1
     have hsepR : arena+12*2^h+2*q*coefficientDim h+
         2*2^(nextExponent h) ≤ arena+256*2^h := by
      simpa only [NLAQuotientProductDFSLayout.rightBase,NLAQuotientProductDFSLayout.childArena,
        coefficientDim_eq,Nat.mul_assoc] using hrows.2
     have hChildS : 1 ≤ 2*S+h%2 := by omega
     have hChildStack : (2*S+h%2+1)*2^(depth (nextExponent h)) ≤ 2*(hRoot+1) := by
      exact (NLAQuotientProductDFSLayout.push_depth_bound h S hactive).trans hstack
     exact ih (nextExponent h) (nextExponent_lt h hactive)
      (arena+256*2^h) (2*S+h%2)
      (arena+4*2^h+2*q*coefficientDim h) (arena+12*2^h+2*q*coefficientDim h)
      v hvpc hgv hvh hva hvS hvl hvr hChildS hChildStack hsepL hsepR
    obtain ⟨tl,last,hel,hlp,hInvariant,hLoopTime⟩ :=
     NLAQuotientProductDFSLoop.loop_execution hRoot arenaRoot aRoot bRoot
      h arena S B start basis basis hbp hgb hInvariant0 hactive hS hChild
    have hgl : Globals hRoot arenaRoot aRoot bRoot last :=
     invariant_globals hRoot arenaRoot aRoot bRoot h arena S (transformLength h)
      start basis last hgn hInvariant
    obtain ⟨tf,final,hef,hfp,hres,hfTime⟩ :=
     NLAQuotientProductDFSFinish.finish_node hRoot arenaRoot aRoot bRoot
      h arena a b S start basis last hlp hgl hSpectra hInvariant
    have hrFinal : NodeResult h arena a b S s final :=
     nodeResult_rebase h arena a b S s start final hres hum hug hui
      (fun i _=>congrFun hure i)
    have he1:=NLAScalarTrialSelector.execute_trans dfsProgram
     (NLAQuotientProductShapeRoot.shapeClock h+1) 1 s u start heu heStart
    have he2:=NLAScalarTrialSelector.execute_trans dfsProgram
     (NLAQuotientProductShapeRoot.shapeClock h+1+1) tp s start basis he1 hep
    have he3:=NLAScalarTrialSelector.execute_trans dfsProgram
     (NLAQuotientProductShapeRoot.shapeClock h+1+1+tp) tl s basis last he2 hel
    have he4:=NLAScalarTrialSelector.execute_trans dfsProgram
     (NLAQuotientProductShapeRoot.shapeClock h+1+1+tp+tl) tf s last final he3 hef
    refine ⟨NLAQuotientProductShapeRoot.shapeClock h+1+1+tp+tl+tf,
     final,he4,hfp,hrFinal,?_⟩
    have hLoopBound:=hLoopTime.trans (Nat.add_le_add_right
      (NLAQuotientProductDFSLoop.loopClock_bound h S B) 1)
    calc
     _ ≤ NLAQuotientProductShapeRoot.shapeClock h+2+6100*2^h*(h+1)+
         ((transformLength h)*(B+NLAQuotientProductDFSRestore.restoreClock h S+
           18*coefficientDim h+71)+16*2^h+1)+3000*2^h*(h+1) := by omega
     _ ≤ (transformLength h)*B+6*(hRoot+1)*(transformLength h)+localConstant*2^h*(h+1) :=
      local_tick_bound hRoot h S B hstack
     _ = nodeBudget hRoot h := (nodeBudget_step hRoot h hactive).symm

end NLAQuotientProductDFSExecution
