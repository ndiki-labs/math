module
import all C13CliqueThreeEdgeBudget

/-! Christian Hissibini, private. A cycle on at least five marked
vertices contains a four-edge exterior return with distinct anchors. -/
namespace Erdos556External.C13CliqueEightMarkedRemainder

open RamseyC12 C12RostaFrame C12CliqueExteriorPaths C13CliqueRestrictedEar
open C12ShortCircumference (relation edge_count)
open RamseyC9 (cycleStep)
set_option autoImplicit false

theorem paid {n : Nat} (G : Graph n) (f : Fin 8 ↪ Fin n) (H : Finset (Fin n))
    (out : ∀ x∈H,x∉Set.range f) (mark : ∀ x∈H,2≤(attachments G f x).card)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true) (avoid : ¬G.ContainsCycle 13) :
    G.edgeCountIn H.toList≤2*H.card := by
  classical
  let g (i : Fin H.card) : Fin n := (H.equivFin.symm i).val
  have once : Function.Injective g := fun _ _ eq=>H.equivFin.symm.injective (Subtype.ext eq)
  have aligns (i : Fin H.card) : g i∈H := (H.equivFin.symm i).property
  have order : ((List.finRange H.card).map g).Perm H.toList := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map once) H.nodup_toList).mpr
    intro x
    simp only [List.mem_map,List.mem_finRange,true_and,Finset.mem_toList]
    exact ⟨fun ⟨i,eq⟩=>eq ▸ aligns i,fun h=>⟨H.equivFin ⟨x,h⟩,by simp [g]⟩⟩
  have count := G.edgeCountIn_induced g once (List.finRange H.card)
  rw [Graph.edgeCountIn_finRange,G.edgeCountIn_perm order] at count
  rw [←count,←edge_count]
  suffices short : ¬(relation (G.induced g once)).HasCycleAtLeast 5 from
    (C13CliqueThreeEdgeBudget.cap_of_short_cycles _ short).trans (by omega)
  rintro ⟨k,large,w,inj,links⟩
  let R : Rim G k := ⟨⟨g∘w,once.comp inj⟩,fun i j eq=>by
    have next : cycleStep i 1=j := Fin.ext eq.symm
    have edge := links i
    rw [next] at edge
    change G.adj (g (w i)) (g (w j))=true
    exact edge⟩
  let a : Fin k := ⟨0,by omega⟩
  let b := cycleStep a 4
  obtain ⟨cut⟩ := C13PathsOnDisjointSets.rim G R (by omega : 4 < k) (Or.inl (rfl : cycleStep a 4=b))
  have atLeft := aligns (w a)
  have atRight := aligns (w b)
  have lMany : 2≤(attachments G f (R.vertices a)).card := mark _ atLeft
  have rLive : 0<(attachments G f (R.vertices b)).card := by have := mark _ atRight;change 2≤(attachments G f (R.vertices b)).card at this;omega
  obtain ⟨u,v,ne,left,right⟩ := distinct_labels lMany rLive
  have clean (i : Fin 5) : cut.path.vertex i∉Set.range f := by
    obtain ⟨r,eq⟩ := cut.contained i
    exact eq ▸ out _ (aligns (w r))
  exact avoid (forbidden_length G f clique (by decide) (by decide)
    ⟨R.vertices a,R.vertices b,u,v,ne,left,right,cut.path,clean⟩)

#print axioms paid
end Erdos556External.C13CliqueEightMarkedRemainder
