module
import all C13Bipartite39TwoKernels

/-! Christian Hissibini, private. Same-colour bridge for the two
actual six/seven kernels of a bipartite block of order 39. -/
namespace Erdos556External.C13Bipartite39SameColour

open Erdos556 C13Bipartite39TwoKernels
open C13PathsOnDisjointSets (On)
open C13Bipartite39BicolourInputs (Input)
set_option autoImplicit false

private theorem pick {k : Nat} (S : Finset (Fin 49)) (supply : k+1≤S.card)
    (x : Fin 49) (mem : x∈S) :
    ∃ f : Fin (k+1)↪Fin 49, f 0=x ∧ ∀ i,f i∈S := by
  classical
  let V := ↥(S : Set (Fin 49))
  have size : Fintype.card V=S.card := by simp [V]
  let e := (finCongr size.symm).trans (Fintype.equivFin V).symm
  let a : V := ⟨x,mem⟩
  let zero : Fin S.card := ⟨0,by omega⟩
  let f := e.trans (Equiv.swap (e zero) a)
  let g (i : Fin (k+1)) := f (Fin.castLE supply i)
  have injective : Function.Injective g := by
    intro i j eq
    have h := congrArg (fun j : Fin S.card=>j.val) (f.injective eq)
    exact Fin.ext h
  refine ⟨⟨fun i=>(g i).val,fun i j h=>injective (Subtype.ext h)⟩,?_,fun i=>(g i).property⟩
  have atZero : Fin.castLE supply (0 : Fin (k+1))=zero := Fin.ext rfl
  change (f (Fin.castLE supply 0)).val=x
  rw [atZero]
  exact congrArg Subtype.val (Equiv.swap_apply_left (e zero) a)

private theorem cross_path (G : RamseyC9.Graph 49) (A B : Finset (Fin 49))
    (aSize : 6≤A.card) (bSize : 6≤B.card) (apart : Disjoint A B)
    (links : ∀ a∈A,∀ b∈B,G.Adj a b) {x y : Fin 49} (hx : x∈A) (hy : y∈B) :
    Nonempty (On G 11 x y (↑(A∪B) : Set (Fin 49))) := by
  obtain ⟨a,first,onA⟩ := pick (k:=5) A aSize x hx
  obtain ⟨b,finish,onB⟩ := pick (k:=5) B bSize y hy
  let j (i : Fin 12) : Fin 6 := ⟨i.val/2,by omega⟩
  let f (i : Fin 12) := if i.val%2=0 then a (j i) else b (j i).rev
  have split (i k : Fin 6) : a i≠b k := fun eq=>
    Finset.disjoint_left.mp apart (onA i) (eq.symm ▸ onB k)
  have sameHalf (i k : Fin 12) (h : j i=j k) (parity : i.val%2=k.val%2) : i=k := by
    have half := congrArg Fin.val h
    change i.val/2=k.val/2 at half
    exact Fin.ext (by omega)
  refine ⟨⟨⟨f,?_,?_,?_,?_⟩,?_⟩⟩
  · intro i k eq
    by_cases ei : i.val%2=0 <;> by_cases ek : k.val%2=0 <;> simp only [f,ei,ek,ite_true,ite_false] at eq
    · exact sameHalf i k (a.injective eq) (ei.trans ek.symm)
    · exact (split _ _ eq).elim
    · exact (split _ _ eq.symm).elim
    exact sameHalf i k (Fin.rev_injective (b.injective eq)) (by omega)
  · exact first
  · exact finish
  · intro i
    have succHalf : (j i.succ).val=(i.val+1)/2 := rfl
    have castHalf : (j i.castSucc).val=i.val/2 := rfl
    by_cases even : i.val%2=0
    · have odd : i.succ.val%2≠0 := by change (i.val+1)%2≠0;omega
      simpa only [f,show i.castSucc.val%2=0 from even,odd,ite_true,ite_false] using
        links (a (j i.castSucc)) (onA _) (b (j i.succ).rev) (onB _)
    · have evenNext : i.succ.val%2=0 := by change (i.val+1)%2=0;omega
      simpa only [f,show i.castSucc.val%2≠0 from even,evenNext,ite_true,ite_false] using
        G.symmetric (links (a (j i.succ)) (onA _) (b (j i.castSucc).rev) (onB _))
  · intro i
    by_cases even : i.val%2=0
    · simp only [f,even,ite_true]
      exact Finset.mem_union_left _ (onA _)
    simp only [f,even,ite_false]
    exact Finset.mem_union_right _ (onB _)

private theorem choose_clique (colour : EdgeColouring 49) (symm : ∀ u v,colour u v=colour v u)
    (outside inside : Fin 3) {H : Set (Fin 49)} (K : Kernel colour outside inside H)
    (w : Fin 49) (fresh : w∉H) (paint : ∀ x∈H,colour w x=outside ∨ colour w x=inside)
    (no13 : ¬MonochromaticCycle 13 colour) :
    (∀ x∈K.small,colour w x=inside) ∨ (∀ x∈K.large,colour w x=inside) := by
  classical
  by_contra absent
  push Not at absent
  obtain ⟨⟨x,hx,noA⟩,⟨y,hy,noB⟩⟩ := absent
  let G := RamseyC9.colourGraph colour symm outside
  have xw : x≠w := fun eq=>fresh (eq ▸ K.inSmall x hx)
  have yw : y≠w := fun eq=>fresh (eq ▸ K.inLarge y hy)
  have linkX : G.Adj w x := ⟨xw.symm,(paint x (K.inSmall x hx)).resolve_right noA⟩
  have linkY : G.Adj w y := ⟨yw.symm,(paint y (K.inLarge y hy)).resolve_right noB⟩
  obtain ⟨P⟩ := cross_path G K.small K.large (by rw [K.sizeSmall]) (by rw [K.sizeLarge];decide) K.separate
    (fun x hx y hy=>⟨fun eq=>Finset.disjoint_left.mp K.separate hx (eq.symm ▸ hy),K.across x hx y hy⟩) hx hy
  let Q := P.path.snoc w (fun i eq=>by
    have u : P.path.vertex i∈K.small∪K.large := P.contained i
    exact (Finset.mem_union.mp u).elim (fun a=>fresh (eq ▸ K.inSmall _ a)) (fun b=>fresh (eq ▸ K.inLarge _ b)))
    (G.symmetric linkY)
  exact no13 ⟨Q.vertex,Q.injective,outside,fun i=>(G.cycle_embedding_of_closed_path Q linkX i).2⟩

private theorem clique_path (G : RamseyC9.Graph 49) (D : Finset (Fin 49)) (large : 6≤D.card)
    (clique : ∀ x∈D,∀ y∈D,x≠y→G.Adj x y) (len : Nat) (lo : 0<len) (hi : len≤5) :
    ∃ u v,Nonempty (On G len u v (↑D : Set (Fin 49))) := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<D.card by omega)
  obtain ⟨f,_,inD⟩ := pick (k:=5) D large x hx
  have room : len<6 := by omega
  obtain ⟨P,support⟩ := G.clique_paths f f.injective
    (fun i j ne=>clique _ (inD _) _ (inD _) (fun h=>ne (f.injective h))) 0 1 (by decide) lo room
  exact ⟨f 0,f 1,⟨⟨P,fun i=>by obtain ⟨j,eq⟩:=support i; rw [eq];exact inD j⟩⟩⟩

theorem excludes (colour : EdgeColouring 49) (symm : ∀ u v,colour u v=colour v u)
    (red green outsideA outsideB inner : Fin 3) (S : Input colour red green)
    (paletteA : outsideA=red ∧ inner=green ∨ outsideA=green ∧ inner=red)
    (paletteB : outsideB=red ∧ inner=green ∨ outsideB=green ∧ inner=red)
    (K : Kernel colour outsideA inner (Set.range S.A))
    (L : Kernel colour outsideB inner (Set.range S.B))
    (no13 : ¬MonochromaticCycle 13 colour) : False := by
  classical
  let W := ↥(S.witnesses : Set (Fin 49))
  let G := RamseyC9.colourGraph colour symm inner
  have aColour (w : W) (x : Fin 49) (hx : x∈Set.range S.A) : colour w.val x=outsideA ∨ colour w.val x=inner := by
    obtain ⟨i,rfl⟩ := hx
    have c := S.intoA w.val w.property i
    rcases paletteA with ⟨h,k⟩|⟨h,k⟩
    · simpa [h,k] using c
    simpa [h,k] using c.symm
  have bColour (w : W) (x : Fin 49) (hx : x∈Set.range S.B) : colour w.val x=outsideB ∨ colour w.val x=inner := by
    obtain ⟨i,rfl⟩ := hx
    have c := S.intoB w.val w.property i
    rcases paletteB with ⟨h,k⟩|⟨h,k⟩
    · simpa [h,k] using c
    simpa [h,k] using c.symm
  have freshA (w : W) : w.val∉Set.range S.A :=
    fun ⟨i,eq⟩=>S.freshA i (eq.symm ▸ w.property)
  have freshB (w : W) : w.val∉Set.range S.B :=
    fun ⟨i,eq⟩=>S.freshB i (eq.symm ▸ w.property)
  let CliA (s : Bool) := if s then K.large else K.small
  let CliB (s : Bool) := if s then L.large else L.small
  have chooseA (w : W) : ∃ s : Bool,∀ x∈CliA s,colour w.val x=inner := by
    rcases choose_clique colour symm outsideA inner K w.val (freshA w) (aColour w) no13 with p|p
    · exact ⟨false,p⟩
    exact ⟨true,p⟩
  have chooseB (w : W) : ∃ s : Bool,∀ x∈CliB s,colour w.val x=inner := by
    rcases choose_clique colour symm outsideB inner L w.val (freshB w) (bColour w) no13 with p|p
    · exact ⟨false,p⟩
    exact ⟨true,p⟩
  let tag (w : W) := (Classical.choose (chooseA w),Classical.choose (chooseB w))
  obtain ⟨u,v,ne,matching⟩ : ∃ u v : W,u≠v ∧ tag u=tag v := by
    by_contra! none
    have inj : Function.Injective tag := by intro u v eq;by_contra h;exact none u v h eq
    have bound := Fintype.card_le_of_injective tag inj
    have witnesses : Fintype.card W=10 := by simpa [W] using S.count
    simp [witnesses] at bound
  let A := CliA (tag u).1
  let B := CliB (tag u).2
  have aMem (x : Fin 49) (hx : x∈A) : x∈Set.range S.A := by
    change x∈CliA (tag u).1 at hx
    unfold CliA at hx
    split at hx
    · exact K.inLarge x hx
    exact K.inSmall x hx
  have bMem (x : Fin 49) (hx : x∈B) : x∈Set.range S.B := by
    change x∈CliB (tag u).2 at hx
    unfold CliB at hx
    split at hx
    · exact L.inLarge x hx
    exact L.inSmall x hx
  have aSize : 6≤A.card := by dsimp [A,CliA];split <;> simp [K.sizeSmall,K.sizeLarge]
  have bSize : 6≤B.card := by dsimp [B,CliB];split <;> simp [L.sizeSmall,L.sizeLarge]
  have cliqueA (x : Fin 49) (hx : x∈A) (y : Fin 49) (hy : y∈A) (diff : x≠y) : G.Adj x y := by
    refine ⟨diff,?_⟩
    dsimp [A,CliA] at hx hy
    split at hx
    · rename_i h
      rw [ite_eq_left h] at hy
      exact K.insideLarge x hx y hy diff
    rename_i h
    rw [ite_eq_right h] at hy
    exact K.insideSmall x hx y hy diff
  have cliqueB (x : Fin 49) (hx : x∈B) (y : Fin 49) (hy : y∈B) (diff : x≠y) : G.Adj x y := by
    refine ⟨diff,?_⟩
    dsimp [B,CliB] at hx hy
    split at hx
    · rename_i h
      rw [ite_eq_left h] at hy
      exact L.insideLarge x hx y hy diff
    rename_i h
    rw [ite_eq_right h] at hy
    exact L.insideSmall x hx y hy diff
  have fromA (w : W) (same : (tag w).1=(tag u).1) (x : Fin 49) (hx : x∈A) : G.Adj w.val x := by
    refine ⟨fun eq=>freshA w (eq.symm ▸ aMem x hx),?_⟩
    apply Classical.choose_spec (chooseA w) x
    change x∈CliA (tag w).1
    rwa [same]
  have fromB (w : W) (same : (tag w).2=(tag u).2) (x : Fin 49) (hx : x∈B) : G.Adj w.val x := by
    refine ⟨fun eq=>freshB w (eq.symm ▸ bMem x hx),?_⟩
    apply Classical.choose_spec (chooseB w) x
    change x∈CliB (tag w).2
    rwa [same]
  have uv : u.val≠v.val := fun eq=>ne (Subtype.ext eq)
  obtain ⟨a,a',⟨P⟩⟩ := clique_path G A aSize cliqueA 4 (by decide) (by decide)
  obtain ⟨b,b',⟨Q⟩⟩ := clique_path G B bSize cliqueB 5 (by decide) (by decide)
  let P' := P.path.snoc u.val (fun i eq=>freshA u (eq ▸ aMem _ (P.contained i)))
    (G.symmetric (fromA u rfl a' (C13PathsOnDisjointSets.tail_mem P)))
  have onP' : ∀ i,P'.vertex i∈insert u.val (↑A : Set (Fin 49)) := by
    intro i
    induction i using Fin.lastCases with
    | last => rw [P'.last];exact Set.mem_insert _ _
    | cast i =>
      have mem := P.contained i
      exact Set.mem_insert_of_mem _ (by simpa [P',RamseyC9.Graph.SimplePath.snoc] using mem)
  have separated : Disjoint (insert u.val (↑A : Set (Fin 49))) (↑B : Set (Fin 49)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases hx with same |old
    · exact freshB u (same ▸ bMem x hy)
    obtain ⟨i,hi⟩ := aMem x old
    obtain ⟨j,hj⟩ := bMem x hy
    exact S.apart i j (hi.trans hj.symm)
  let joined := C13PathsOnDisjointSets.connect ⟨P',onP'⟩ Q separated
    (fromB u rfl b (C13PathsOnDisjointSets.head_mem Q))
  let closed := joined.path.snoc v.val (fun i eq=>by
    rcases joined.contained i with h|h
    · rcases h with same|mem
      · exact uv (same.symm.trans eq)
      exact freshA v (eq ▸ aMem _ mem)
    exact freshB v (eq ▸ bMem _ h))
    (G.symmetric (fromB v (congrArg Prod.snd matching.symm) b' (C13PathsOnDisjointSets.tail_mem Q)))
  exact no13 ⟨closed.vertex,closed.injective,inner,fun i=>
    (G.cycle_embedding_of_closed_path closed (fromA v (congrArg Prod.fst matching.symm)
      a (C13PathsOnDisjointSets.head_mem P)) i).2⟩

#print axioms excludes
end Erdos556External.C13Bipartite39SameColour
