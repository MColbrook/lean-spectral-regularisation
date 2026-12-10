module

public import SpectralRegularisation.Implementation.RootBatchOccupiedThinFactorWorkspaceWork
public import SpectralRegularisation.Implementation.RootBatchReferenceConstructThinCompleteWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
  NLARootIndividualReference NLARootBatch.ReferencePrecision NLABalancedRecoveryStageSequence NLARootLocalStagePotential
  NLAIndividualReferenceSelector NLARootBatch.Packed NLALocalIterationLowNumeratorInitializationProgram
theorem thin_words_cap {m w n:ℕ}(rows:m≤n)(width:w≤n):
    2*(m*w)+2*m+thinFactorWords m w≤200*(n+1)^2:=by
  calc
    _ ≤ 2*(n*n)+2*n+thinFactorWords n n:=by unfold thinFactorWords arenaWords;gcongr
    _ ≤ _:=by unfold thinFactorWords arenaWords;nlinarith only [Nat.zero_le n,Nat.zero_le (n*n)]
theorem one_thin_group_space {p:Parameters}{r l F G:ℕ}(D:SourceData p.n r l)(ready:MachineState)(left:Bool)
    (width:numeratorWidth left r l≤p.n):
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let lev:=orderedLevel lv
    ∀(g:Fin (groupCount lev))(s f:MachineState){t:ℕ},s.pc=0 → s.indices 178100=p.n → s.indices 181220=g.val →
      StoredRun lev (s.indices 180013) g s.memory → s.indices 180013+5*g.val+5≤s.indices 31 →
      descriptorPointer left s+21≤s.indices 31 → SourceView p.n lv D.X₀ D.W₀ D.eigenvals F s →
      NumeratorInputs D G s → G≤s.indices 31 → execute (constructThinGroup left) t s=some f → Halted (constructThinGroup left) f →
      f.indices 31≤s.indices 31+200*(p.n+1)^2:=by
  intro lv lev g s f t pc dim cnt row raw slot view nums cap run stop
  obtain ⟨v,u,h,a,b,c,q,U,go,done,exe,halt,_,_,_,_,_,record,_⟩:=construct_thin_group_complete D ready left g s pc dim cnt row raw slot view nums cap
  have equ:= (execute_halted_trace_unique _ _ _ _ _ _ run exe stop halt).2
  have fr:=occupied_factor_space D ready left g s pc dim cnt row view nums cap go done
  have ht:=height_run_start_size lev g
  have high:=height_le_dimension lev g
  have sum:=thin_words_cap (show groupSize lev g≤p.n by omega) width
  change b.indices 31≤s.indices 31+2*(groupSize lev g*numeratorWidth left r l)+2*groupSize lev g+
    thinFactorWords (groupSize lev g) (numeratorWidth left r l) at fr
  rw [equ,record.front]
  exact fr.trans (by simpa only [Nat.add_assoc] using Nat.add_le_add_left sum (s.indices 31))
end NLARootBatch.ReferenceTransport
end
