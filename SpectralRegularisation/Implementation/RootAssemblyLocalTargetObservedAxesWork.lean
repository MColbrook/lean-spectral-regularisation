module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetAnyAxisWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetAllLevelRecordsWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetBlockPartitionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry
def groupKey {k:ℕ}(z:ℂ)(j:ℕ):GridKey:=
  offsetCell 20 (sourceKey (cellWidth (j/1681)) z) ((listStencil 20)[j%1681]'(by
    rw [(list_stencil 20).2.2];exact Nat.mod_lt _ (by decide)))
structure TargetAxisData {k:ℕ}(x:Fin k→ℂ)(z:ℂ)(T q cap W bit label:ℕ)(axes:ℕ→Axis):Prop where
  models:∀ j,j<(T+1)*1681 → ∃ l u flag,LocatedRange x (j/1681) (groupKey (k:=k) z j) l u ∧
    (flag=1 ↔ groupKey (k:=k) z j∈acceptedKeys x z T (j/1681)) ∧ (flag=0 ∨ flag=1) ∧
    axes j=taylorAxis (j/1681) k q cap j l flag
  final:axes ((T+1)*1681)=singletonAxis ((T+1)*1681) cap bit W label T
  starts:∀ j,j≤(T+1)*1681 → (axes j).offset=localBlockStart cap j
  sizes:∀ j,j≤(T+1)*1681 → (axes j).count=localBlockSize ((T+1)*1681) cap j
  live:∀ j,j≤(T+1)*1681 → (axes j).active=0 ∨ (axes j).first+(axes j).active≤W+k+1
theorem target_stored_group {k T base:ℕ}{x:Fin k→ℂ}{z:ℂ}{a:MachineState}
    (data:TargetRecordsAt x z T base (T+1) a)(j:ℕ)(bound:j<(T+1)*1681):
    StoredCandidate x z T (j/1681) (groupKey (k:=k) z j) (base+4*j) a.memory:=by
  have valid:j/1681<T+1:=(Nat.div_lt_iff_lt_mul (by decide)).mpr bound
  have rem:j%1681<(listStencil 20).length:=by rw [(list_stencil 20).2.2];exact Nat.mod_lt _ (by decide)
  have item:=data _ valid _ rem
  have eq:(j/1681)*1681+j%1681=j:=by rw [Nat.mul_comm];exact Nat.div_add_mod _ _
  simpa only [eq,groupKey] using item
theorem axes_of_received_records {k T base q cap:ℕ}{x:Fin k→ℂ}{z:ℂ}{a:MachineState}
    (data:TargetRecordsAt x z T base (T+1) a)(choice:NearChoice x z T a):
    let W:=(T+1)*k*q
    ∃ axes,TargetAxisData x z T q cap W (a.indices 190565) (a.indices 190566) axes:=by
  intro W
  classical
  let G:=(T+1)*1681
  have pkg:∀ j,j<G → ∃ ax:Axis,(∃ l u flag,LocatedRange x (j/1681) (groupKey (k:=k) z j) l u ∧
      (flag=1 ↔ groupKey (k:=k) z j∈acceptedKeys x z T (j/1681)) ∧ (flag=0 ∨ flag=1) ∧
      ax=taylorAxis (j/1681) k q cap j l flag) ∧ ax.offset=j*cap ∧ ax.count=cap ∧
      (ax.active=0 ∨ ax.first+ax.active≤W+k+1):=by
    intro j hj
    obtain ⟨l,u,b,range,on,binary,_⟩:=target_stored_group data j hj
    have hl:j/1681<T+1:=(Nat.div_lt_iff_lt_mul (by decide)).mpr hj
    have active:b=1 → l<k:=by
      intro one;obtain ⟨i,_,key⟩:=Finset.mem_image.mp (on.mp one)
      exact lt_of_lt_of_le (range.occupied.mpr ⟨i,key⟩) range.cap
    refine ⟨_,⟨l,u,b,range,on,binary,rfl⟩,rfl,rfl,?_⟩
    rcases taylor_axis_within (j/1681) T k q j cap l b (by omega) binary active with zero|within
    · exact Or.inl zero
    · exact Or.inr (within.trans (by dsimp [W];omega))
  let singleton:=singletonAxis G cap (a.indices 190565) W (a.indices 190566) T
  let axes:=fun j=>if small:j<G then Classical.choose (pkg j small) else singleton
  have last:axes G=singleton:=by simp [axes]
  refine ⟨axes,?_,last,?_,?_,?_⟩
  · intro j small;change j<G at small;simpa only [axes,dif_pos small] using (Classical.choose_spec (pkg j small)).1
  · intro j within;by_cases small:j<G
    · simpa only [axes,dif_pos small,localBlockStart] using (Classical.choose_spec (pkg j small)).2.1
    · have eq:j=G:=by change j≤G at within;omega
      subst j;rw [last];rfl
  · intro j within;by_cases small:j<G
    · change (axes j).count=localBlockSize G cap j
      simpa only [axes,dif_pos small,localBlockSize,if_neg small.ne] using (Classical.choose_spec (pkg j small)).2.2.1
    · have eq:j=G:=by change j≤G at within;omega
      subst j;rw [last];simp [singleton,singletonAxis,localBlockSize,G]
  · intro j within;by_cases small:j<G
    · simpa only [axes,dif_pos small] using (Classical.choose_spec (pkg j small)).2.2.2
    · have eq:j=G:=by change j≤G at within;omega
      subst j;rw [last];exact singleton_axis_within choice
end NLARootBatch.LocalTarget
end
