module

public import SpectralRegularisation.Implementation.QuotientProductDFSEffectsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductDFSRestore
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAQuotientProductDFSProgram NLAQuotientProductDFSCalls NLAQuotientProductDFSCached
open NLAQuotientProductDFSSmallCalls NLAQuotientProductDFSEffects NLAQuotientProductBFSShape

def restoreClock (h S : ℕ) : ℕ := 3*S+3*h+NLAQuotientProductShapeRoot.shapeClock h+28

theorem restore_parent (hRoot arenaRoot aRoot bRoot h arena S : ℕ)
    (s : MachineState) (hp : s.pc=address 25) (hg : Globals hRoot arenaRoot aRoot bRoot s)
    (hn : NodeData (nextExponent h) (arena+256*2^h) (2*S+h%2) s) (hS : 1 ≤ S) :
    ∃final,execute dfsProgram (restoreClock h S) s=some final ∧ final.pc=address 32 ∧
      NodeData h arena S final ∧ final.indices 73800=arena+256*2^h ∧ ControlFrame s final := by
 let start : MachineState:={s with pc:=address 26}
 have hbranch:=branch_execution 25 73103 73092 (address 38) (address 26) (by decide) rfl s hp
 have heStart : execute dfsProgram 1 s=some start := by
  simpa only [hn.stack_eq,hg.two_eq,if_neg (by omega : ¬(2*S+h%2<2))] using hbranch
 have hfStart : ControlFrame s start := ⟨rfl,fun _ _=>rfl,fun _ _ _=>rfl,fun _ _=>rfl⟩
 have hgStart:=control_globals hRoot arenaRoot aRoot bRoot s start hg hfStart
 have hnStart : NodeData (nextExponent h) (arena+256*2^h) (2*S+h%2) start :=
  node_transfer _ _ _ s start hn (fun _ _=>rfl)
 let a:=prepared 26 27 restoreAssignments start
 have hea:=setup_execution 26 27 restoreAssignments (by decide) rfl start rfl
 have hfa:=prepared_control 26 27 restoreAssignments (by simp [PhaseAssignments]) start
 have hga:=control_globals hRoot arenaRoot aRoot bRoot start a hgStart hfa
 have hda : a.indices 73800=arena+256*2^h ∧ a.indices 73801=nextExponent h ∧
     a.indices 62200=2*S+h%2 := by
  simpa only [a,prepared_indices] using
   restore_ready hRoot arenaRoot aRoot bRoot (nextExponent h) (arena+256*2^h) (2*S+h%2)
    start hgStart hnStart
 obtain ⟨b,heb,hbp,hbq,hbr,hfb⟩:=half_call 27 28 (2*S+h%2) (by decide) rfl a rfl hda.2.2
 have hdiv : (2*S+h%2)/2=S := by omega
 have hmod : (2*S+h%2)%2=h%2 := by omega
 rw [hdiv] at heb hbq
 rw [hmod] at hbr
 have hgb:=control_globals hRoot arenaRoot aRoot bRoot a b hga (leaf_control a b hfb)
 have hbChild : b.indices 73800=arena+256*2^h :=
  (hfb.indexFrame _ (by omega)).trans hda.1
 have hbNext : b.indices 73801=nextExponent h :=
  (hfb.indexFrame _ (by omega)).trans hda.2.1
 let c:=prepared 28 29 exponentAssignments b
 have hec:=setup_execution 28 29 exponentAssignments (by decide) rfl b hbp
 have hfc:=prepared_control 28 29 exponentAssignments (by simp [PhaseAssignments]) b
 have hgc:=control_globals hRoot arenaRoot aRoot bRoot b c hgb hfc
 have hdc : c.indices 73100=h ∧ c.indices 73103=S ∧ c.indices 62300=h := by
  simpa only [c,prepared_indices] using exponent_ready hRoot arenaRoot aRoot bRoot h S b hgb hbNext hbq hbr
 have hcChild : c.indices 73800=arena+256*2^h :=
  (prepared_index_if 28 29 exponentAssignments b 73800 (by simp [exponentAssignments,destination])).trans hbChild
 obtain ⟨d,hed,hdp,hdN,hfd⟩:=power_call 29 30 h (by decide) rfl c rfl hdc.2.2
 have hgd:=control_globals hRoot arenaRoot aRoot bRoot c d hgc (leaf_control c d hfd)
 have hdChild : d.indices 73800=arena+256*2^h :=
  (hfd.indexFrame _ (by omega)).trans hcChild
 have hdExponent : d.indices 73100=h := (hfd.indexFrame _ (by omega)).trans hdc.1
 have hdStack : d.indices 73103=S := (hfd.indexFrame _ (by omega)).trans hdc.2.1
 let e:=prepared 30 31 arenaAssignments d
 have hee:=setup_execution 30 31 arenaAssignments (by decide) rfl d hdp
 have hfe:=prepared_control 30 31 arenaAssignments (by simp [PhaseAssignments]) d
 have hge:=control_globals hRoot arenaRoot aRoot bRoot d e hgd hfe
 have heArena : e.indices 73102=arena := by
  rw [show e.indices=(run arenaAssignments d).indices from prepared_indices 30 31 arenaAssignments d]
  exact arena_ready hRoot arenaRoot aRoot bRoot h arena d hgd hdChild hdN
 have heExponent : e.indices 73100=h :=
  (prepared_index_if 30 31 arenaAssignments d 73100 (by simp [arenaAssignments,destination])).trans hdExponent
 have heStack : e.indices 73103=S :=
  (prepared_index_if 30 31 arenaAssignments d 73103 (by simp [arenaAssignments,destination])).trans hdStack
 have heChild : e.indices 73800=arena+256*2^h :=
  (prepared_index_if 30 31 arenaAssignments d 73800 (by simp [arenaAssignments,destination])).trans hdChild
 obtain ⟨final,heFinal,hfp,hshape,hfFinal⟩:=
  shape_call 31 32 h arena (by decide) rfl e rfl heExponent heArena
 have hFinalStack : final.indices 73103=S :=
  (hfFinal.indexFrame _ (by simp [NLAQuotientProductShapeCached.Protected])).trans heStack
 have hFinalChild : final.indices 73800=arena+256*2^h :=
  (hfFinal.indexFrame _ (by simp [NLAQuotientProductShapeCached.Protected])).trans heChild
 have compose : ∀(x y z : MachineState)(u v : ℕ),
     execute dfsProgram u x=some y → execute dfsProgram v y=some z →
     execute dfsProgram (u+v) x=some z := by
  intro x y z u v hu hv
  rw [execute_add,hu,Option.bind_some,hv]
 have h01:=compose s start a _ _ heStart hea
 have h02:=compose s a b _ _ h01 heb
 have h03:=compose s b c _ _ h02 hec
 have h04:=compose s c d _ _ h03 hed
 have h05:=compose s d e _ _ h04 hee
 have h06:=compose s e final _ _ h05 heFinal
 refine ⟨final,?_,hfp,⟨hshape,hFinalStack⟩,hFinalChild,?_⟩
 · have ht : restoreClock h S=
      1+(restoreAssignments.length+1)+(3*S+7)+(exponentAssignments.length+1)+
      (3*h+6)+(arenaAssignments.length+1)+(NLAQuotientProductShapeRoot.shapeClock h+1) := by
    simp only [restoreClock,restoreAssignments,exponentAssignments,arenaAssignments,
      List.length_cons,List.length_nil]
    omega
   rw [ht]
   exact h06
 · exact control_trans s e final
    (control_trans s d e
      (control_trans s c d
        (control_trans s b c
          (control_trans s a b
            (control_trans s start a hfStart hfa) (leaf_control a b hfb)) hfc)
          (leaf_control c d hfd)) hfe) (shape_control e final hfFinal)

end NLAQuotientProductDFSRestore
