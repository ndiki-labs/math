module
import all Erdos556External.EdgeDeficitBudget
import all Erdos556External.ExteriorBlockReduction
import all Erdos556External.SelectedDegreeBudget
import all Erdos556External.HamiltonConnectedClosure
import all Erdos556External.ActualCoreComponents
namespace Erdos556External.C19Closed
open Erdos556 RamseyC9 EdgeDeficitBudget
open HamiltonConnectedClosure HamiltonConnectedOre
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
universe u
open SimpleGraph in
private theorem restore {T : Type u} [Fintype T] (G : SimpleGraph T) {u v : T}
    (unequal : u≠v)
    (weight : 19≤G.degree u+G.degree v)
    (f : Fin 19 ≃ T)
    (along : ∀ i,((closureOreFact% Erdos556External.HamiltonConnectedOre.addLink) G unequal).Adj
      (f i) (f (Erdos556.next i))) :
    ∃ g : Fin 19 ≃ T, ∀ i,G.Adj (g i) (g (Erdos556.next i)) := by
  classical
  by_cases whole : ∀ i,G.Adj (f i) (f (Erdos556.next i))
  · exact ⟨f,whole⟩
  push Not at whole
  obtain ⟨i,h⟩ := whole
  have bad (j : Fin 19) (missing : ¬G.Adj (f j) (f (Erdos556.next j))) :
      (f j=u ∧ f (Erdos556.next j)=v) ∨ (f j=v ∧ f (Erdos556.next j)=u) := by
    have a := along j
    change G.Adj (f j) (f (Erdos556.next j)) ∨ _ at a
    exact a.resolve_left missing
  have diff : ∀ a b : Fin 19, a=Erdos556.next b → Erdos556.next a≠b := by decide +kernel
  have only (j : Fin 19) (other : j≠i) : G.Adj (f j) (f (Erdos556.next j)) := by
    by_contra missing
    rcases bad j missing with ⟨a,b⟩|⟨a,b⟩ <;> rcases bad i h with ⟨c,d⟩|⟨c,d⟩
    · exact other (f.injective (a.trans c.symm))
    · exact diff _ _ (f.injective (a.trans d.symm)) (f.injective (b.trans c.symm))
    · exact diff _ _ (f.injective (a.trans d.symm)) (f.injective (b.trans c.symm))
    exact other (f.injective (a.trans c.symm))
  let g := (Equiv.addRight (Erdos556.next i)).trans f
  let H : Graph 19 := ⟨fun x y=>G.Adj (g x) (g y),fun e=>e.symm,fun _=>G.irrefl⟩
  have steps : ∀ i : Fin 19, ∀ j : Fin 18, j.castSucc+Erdos556.next i≠i ∧
      Erdos556.next (j.castSucc+Erdos556.next i)=j.succ+Erdos556.next i := by decide +kernel
  let p : H.SimplePath 18 0 18 := {
    vertex := id
    injective := Function.injective_id
    first := rfl
    last := rfl
    consecutive := fun j=>by
      change G.Adj (f (j.castSucc+Erdos556.next i)) (f (j.succ+Erdos556.next i))
      rw [←(steps i j).2]
      exact only _ (steps i j).1 }
  have order : p.vertexList=List.finRange 19 := by
    change (List.finRange 19).map id=_
    rw [List.map_id]
  have degree (j : Fin 19) : G.degree (g j)≤H.degreeIn p.vertexList j := by
    rw [order,←G.card_neighborFinset_eq_degree]
    have equi := (List.nodup_finRange 19).card_eq_countP (P:=H.Adj j)
    refine le_trans ?_ equi.le
    apply Finset.card_le_card_of_injOn g.symm
    · intro x hx
      apply Finset.mem_filter.mpr
      refine ⟨List.mem_toFinset.mpr (List.mem_finRange _),?_⟩
      change G.Adj (g j) (g (g.symm x))
      rw [g.apply_symm_apply]
      exact (G.mem_neighborFinset _ _).mp hx
    exact g.symm.injective.injOn
  have plenty : 19≤G.degree (g 0)+G.degree (g 18) := by
    change 19≤G.degree (f (0+Erdos556.next i))+G.degree (f (18+Erdos556.next i))
    have eq : ∀ i : Fin 19, 18+Erdos556.next i=i := by decide +kernel
    rw [zero_add,eq]
    rcases bad i h with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b,Nat.add_comm]
      exact weight
    rw [a,b]
    exact weight
  obtain ⟨r,inj,cycle,_⟩ := H.cycle_embedding_of_path_endpoint_degree_sum_gt p
    (plenty.trans (Nat.add_le_add (degree 0) (degree 18)))
  let perm : Fin 19 ≃ Fin 19 := Equiv.ofBijective r (Finite.injective_iff_bijective.mp inj)
  exact ⟨perm.trans g,cycle⟩

open SimpleGraph in
private theorem whole {T : Type u} [Fintype T] (G : SimpleGraph T)
    (good : Finset T) (size : Fintype.card T=19) (many : Fintype.card T≤good.card+8)
    (minDegree : ∀ x,9≤G.degree x)
    (high : ∀ x∈good,10≤G.degree x) :
    ∃ f : Fin 19 ≃ T, ∀ i,G.Adj (f i) (f (Erdos556.next i)) := by
  classical
  have room : 2≤Fintype.card T := by omega
  have admissible (H : SimpleGraph T) (inside : G≤H)
      (someMissing : ¬∀ u v : T,u≠v → H.Adj u v) :
      ∃ u v : T,u≠v ∧ ¬H.Adj u v ∧ 19≤H.degree u+H.degree v := by
    have minH (x : T) : 9≤H.degree x := (minDegree x).trans (G.degree_le_of_le inside)
    by_cases clique : ∀ x∈good,∀ y∈good,x≠y → H.Adj x y
    swap
    · push Not at clique
      obtain ⟨x,hx,y,hy,different,missing⟩ := clique
      have xle : G.degree x≤H.degree x := G.degree_le_of_le inside
      have yle : G.degree y≤H.degree y := G.degree_le_of_le inside
      have xa := Nat.mul_le_mul_left 2 xle
      have ya := Nat.mul_le_mul_left 2 yle
      have gx := high x hx
      have gy := high y hy
      exact ⟨x,y,different,missing,by omega⟩
    by_cases joined : ∀ x∈good,∀ y : T,y∉good → H.Adj x y
    swap
    · push Not at joined
      obtain ⟨x,hx,y,hy,noEdge⟩ := joined
      have broad : good.erase x ⊆ H.neighborFinset x := by
        intro z hz
        have mem := Finset.mem_erase.mp hz
        exact (H.mem_neighborFinset _ _).mpr (clique x hx z mem.2 mem.1.symm)
      have count := Finset.card_le_card broad
      rw [Finset.card_erase_of_mem hx,card_neighborFinset_eq_degree] at count
      have floor := minH y
      exact ⟨x,y,fun same=>hy (same ▸ hx),noEdge,by omega⟩
    push Not at someMissing
    obtain ⟨x,y,different,absent⟩ := someMissing
    have outsideX : x∉good := by
      intro hx
      by_cases hy : y∈good
      · exact absent (clique x hx y hy different)
      exact absent (joined x hx y hy)
    have outsideY : y∉good := fun hy=>absent (joined y hy x outsideX).symm
    have stock {v : T} (out : v∉good) : good.card≤H.degree v := by
      rw [←card_neighborFinset_eq_degree]
      exact Finset.card_le_card (fun z hz=>(H.mem_neighborFinset _ _).mpr (joined z hz v out).symm)
    have gx := stock outsideX
    have gy := stock outsideY
    exact ⟨x,y,different,absent,by omega⟩
  let capacity := (⊤ : SimpleGraph T).edgeFinset.card
  have descend : ∀ k,∀ H : SimpleGraph T,G≤H → capacity-H.edgeFinset.card=k →
      ∃ f : Fin 19 ≃ T, ∀ i,H.Adj (f i) (f (Erdos556.next i)) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro H covered missingCount
      by_cases complete : ∀ u v : T,u≠v → H.Adj u v
      · let f := (Fintype.equivFinOfCardEq size).symm
        have neq : ∀ i : Fin 19,i≠Erdos556.next i := by decide +kernel
        exact ⟨f,fun i=>complete _ _ (fun e=>neq i (f.injective e))⟩
      obtain ⟨u,v,unequal,missing,sum⟩ := admissible H covered complete
      let J := (closureOreFact% Erdos556External.HamiltonConnectedOre.addLink) H unequal
      have extendsGraph : H≤J := fun _ _ edge=>Or.inl edge
      have newEdge : J.Adj u v := Or.inr (Or.inl ⟨rfl,rfl⟩)
      have strictly : H<J := lt_of_le_not_ge extendsGraph (fun reverse=>missing (reverse newEdge))
      have grew := Finset.card_lt_card (edgeFinset_strict_mono strictly)
      have cap : J.edgeFinset.card≤capacity := Finset.card_le_card (edgeFinset_mono le_top)
      have smaller : capacity-J.edgeFinset.card<k := by omega
      obtain ⟨f,path⟩ := ih (capacity-J.edgeFinset.card) smaller J (covered.trans extendsGraph) rfl
      exact restore H unequal sum f path
  exact descend (capacity-G.edgeFinset.card) G (le_refl _) rfl


abbrev V := Fin 73

private theorem classify (M : Graph 73) (T : Finset V) (cost : M.edgeCountIn T.toList≤44) :
    (T.filter fun v=>9≤M.degreeIn T.toList v).card≤8 := by
  let D := T.filter fun v=>9≤M.degreeIn T.toList v
  have pay (X : Finset V) (sub : X⊆T) :
      (∑ x∈X,M.degreeIn T.toList x)≤44+Nat.choose X.card 2 := by
    have actual := SelectedDegreeBudget.list_rows M T.toList X.toList T.nodup_toList X.nodup_toList
      (fun _ h=>Finset.mem_toList.mpr (sub (Finset.mem_toList.mp h)))
    rw [←List.sum_toFinset _ X.nodup_toList,Finset.toList_toFinset,Finset.length_toList] at actual
    exact actual.trans (Nat.add_le_add cost (Nat.le_refl _))
  have sum (X : Finset V) (sub : X⊆D) : X.card*9≤∑ x∈X,M.degreeIn T.toList x := by
    have lower : (∑ _∈X,9)≤∑ x∈X,M.degreeIn T.toList x :=
      Finset.sum_le_sum (fun _ h=>(Finset.mem_filter.mp (sub h)).2)
    simpa only [Finset.sum_const,smul_eq_mul] using lower
  have right : D⊆T := Finset.filter_subset _ _
  have few : D.card≤8 := by
    by_contra! many
    obtain ⟨X,sub,k⟩ := Finset.exists_subset_card_eq (show 9≤D.card by omega)
    have limit := (sum _ sub).trans (pay _ (sub.trans right))
    rw [k,show Nat.choose 9 2=36 by decide] at limit
    omega
  exact few


theorem hamilton {G : Graph 73} (free : ¬ExteriorBlockReduction.ContainsExact G 19)
    (U : Finset V) (size : U.card=19)
    (least : ∀ x∈U,9≤G.degreeIn U.toList x)
    (dense : 127≤G.edgeCountIn U.toList) : False := by
  classical
  let M := missing G
  have budget := edges_partition G U.toList U.nodup_toList
  rw [Finset.length_toList,size,show Nat.choose 19 2=171 by decide] at budget
  change G.edgeCountIn U.toList+M.edgeCountIn U.toList=171 at budget
  have few := classify M U (by omega)
  let T := ↥{v : V | v∈U.toList}
  let H : SimpleGraph T := (InitialCoreConnectivity.actualGraph G).induce {v | v∈U.toList}
  let bad (x : V) : Prop := 9≤M.degreeIn U.toList x
  let good := (Finset.univ : Finset T).filter fun x=>¬bad x.val
  have card : Fintype.card T=19 := by
    have same : Fintype.card T=Fintype.card {v : V // v∈U.toList} :=
      Fintype.card_congr (Equiv.refl _)
    rw [same,ActualCoreComponents.family_order _ U.nodup_toList,Finset.length_toList,size]
  have inU (v : T) : v.val∈U := Finset.mem_toList.mp v.property
  have total (v : T) : H.degree v+M.degreeIn U.toList v.val=18 := by
    have deg : TwoPathExtension.degree H.Adj v=G.degreeIn U.toList v.val :=
      ActualCoreComponents.family_degree G _ U.nodup_toList v
    have actual : H.degree v=G.degreeIn U.toList v.val := by
      rw [←deg,TwoPathExtension.degree]
      exact (H.card_neighborSet_eq_degree v).symm.trans (Fintype.card_congr (Equiv.refl _))
    have all := degrees_partition G U.toList v.val
    have trimmed : U.toList.toFinset.filter (fun y=>v.val≠y)=U.erase v.val := by
      ext w
      simp only [Finset.mem_filter,List.mem_toFinset,Finset.mem_toList,Finset.mem_erase]
      exact ⟨fun h=>⟨h.2.symm,h.1⟩,fun h=>⟨h.2,h.1.symm⟩⟩
    rw [←U.nodup_toList.card_eq_countP (P:=fun y=>v.val≠y),trimmed,
      Finset.card_erase_of_mem (inU v),size] at all
    rw [actual]
    exact all
  have bound : Fintype.card T≤good.card+8 := by
    have split := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset T))
      (fun v=>bad v.val)
    rw [Finset.card_univ] at split
    have sub : (Finset.univ.filter fun v : T=>bad v.val).card≤(U.filter bad).card :=
      Finset.card_le_card_of_injOn (fun v=>v.val)
        (fun v h=>Finset.mem_filter.mpr ⟨inU v,(Finset.mem_filter.mp h).2⟩)
        (fun _ _ _ _ h=>Subtype.ext h)
    change (U.filter bad).card≤8 at few
    unfold good
    omega

  have loDeg (v : T) : 9≤H.degree v := by
    have deg : TwoPathExtension.degree H.Adj v=G.degreeIn U.toList v.val :=
      ActualCoreComponents.family_degree G _ U.nodup_toList v
    have actual : H.degree v=G.degreeIn U.toList v.val := by
      rw [←deg,TwoPathExtension.degree]
      exact (H.card_neighborSet_eq_degree v).symm.trans (Fintype.card_congr (Equiv.refl _))
    rw [actual]
    exact least _ (inU v)
  have hi (v : T) (h : v∈good) : 10≤H.degree v := by
    have f := total v
    have g : ¬9≤M.degreeIn U.toList v.val := (Finset.mem_filter.mp h).2
    omega
  obtain ⟨f,edges⟩ := whole H good card bound loDeg hi
  apply free
  exact ⟨fun i=>(f i).val, fun _ _ h=>f.injective (Subtype.ext h),edges⟩

#print axioms hamilton
end Erdos556External.C19Closed
