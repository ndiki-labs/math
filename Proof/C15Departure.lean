module
import all C13ThetaKernel

namespace Erdos556External.C15Departure
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension OddOneGate
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u

def Gap (p i j : Nat) :=
  p=3 ∧ i+3=j ∨ (4≤p ∧ p≤7 ∧ i+4=j) ∨
  (8≤p ∧ p≤9 ∧ i+5=j) ∨ (10≤p ∧ p≤11 ∧ (i+2=j ∨ i+4=j)) ∨ (p=12 ∧ (i+5=j ∨ i+10=j))

private theorem low {p : Nat} (roof : p≤11)
    (f : Fin 6 → Fin (p+1)) (inj : Function.Injective f) :
    ∃ i j,(f i).val+2=(f j).val ∨ (f i).val+4=(f j).val := by
  let g (i : Fin 6) : Fin 4:=⟨(if (f i).val≤5 then 0 else 2)+(f i).val%2,by split<;>omega⟩
  have bad : ¬Function.Injective g := fun h=>by
    have impossible:=Fintype.card_le_of_injective g h
    simp at impossible
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨i,j,same,diff⟩:=bad
  have equal := congrArg Fin.val same
  dsimp [g] at equal
  have uneven : (f i).val≠(f j).val:=fun e=>diff (inj (Fin.ext e))
  by_cases small : (f i).val<(f j).val
  · exact ⟨i,j,by split_ifs at equal<;>omega⟩
  exact ⟨j,i,by split_ifs at equal<;>omega⟩

private theorem modular {p : Nat} (roof : p≤12)
    (f : Fin 6 → Fin (p+1)) (inj : Function.Injective f) :
    ∃ i j,(f i).val+5=(f j).val ∨ (f i).val+10=(f j).val := by
  let g (i : Fin 6) : Fin 5:=⟨(f i).val%5,by omega⟩
  have bad : ¬Function.Injective g := fun h=>by
    have impossible:=Fintype.card_le_of_injective g h
    simp at impossible
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨i,j,same,diff⟩:=bad
  have equal := congrArg Fin.val same
  dsimp [g] at equal
  have uneven : (f i).val≠(f j).val:=fun e=>diff (inj (Fin.ext e))
  by_cases small : (f i).val<(f j).val
  · exact ⟨i,j,by omega⟩
  exact ⟨j,i,by omega⟩

def width (p : Nat) := if p=3 then 3 else if p≤7 then 4 else 5

theorem select {p : Nat} (lo : 3≤p) (hi : p≤12)
    (f : Fin (width p+1)→Fin (p+1)) (unique : Function.Injective f) :
    ∃ i j,Gap p (f i).val (f j).val := by
  by_cases full : 10≤p
  · have norm : width p+1=6 := by unfold width;split_ifs<;>omega
    have selectFull : ∀ n, n=6 → ∀ f : Fin n→Fin (p+1),Function.Injective f →
        ∃ i j,Gap p (f i).val (f j).val := by
      rintro _ rfl f hf
      by_cases last : p≤11
      · obtain ⟨i,j,h⟩:=low last f hf
        exact ⟨i,j,Or.inr (Or.inr (Or.inr (Or.inl ⟨full,last,h⟩)))⟩
      obtain ⟨i,j,h⟩:=modular hi f hf
      exact ⟨i,j,Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,h⟩)))⟩
    exact selectFull _ norm f unique
  have fits : p<2*width p := by unfold width;split_ifs <;>omega
  obtain ⟨i,j,h⟩:=C16DepartureSeven.separated fits f unique
  refine ⟨i,j,?_⟩
  unfold width at h
  unfold Gap
  split_ifs at h <;>omega

theorem route_from_safe_support {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (connected : ∀ S : Set V, S.ncard<width p+1 → (G.induce Sᶜ).Connected)
    (P : Path G.Adj (p+1)) (B : Finset V) (outside : ∀ k,P.vertex k∉B)
    (safe : Safe G B) 
    (arrive : width p+1≤B.card) (room : 3≤p)
    (roof : p≤12) :
    ∃ i j : Fin (p+1), Gap p i.val j.val ∧
      ∃ q : Nat,4≤q ∧ ∃ Q : Path G.Adj (q+1),
        (∀ a b,P.vertex a≠Q.vertex b) ∧
        G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩) ∧
        G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j) := by
  classical
  let A : Finset V := Finset.univ.image P.vertex
  have sizeA : A.card=p+1 := by
    simp only [A,Finset.card_image_of_injective _ P.injective,Finset.card_univ,Fintype.card_fin]
  let d := width p+1
  obtain ⟨a,b,injectA,injectB,length,paths,valid,disjoint⟩ :=
    RoutePathTransport.recruit_indexed G d (fun S small=>connected S (by exact small))
      A B (by rw [sizeA];unfold d width;split_ifs<;>omega) arrive
  have onP (r : Fin d) : ∃ i : Fin (p+1),P.vertex i=a r := by
    obtain ⟨i,_,same⟩ := Finset.mem_image.mp (valid r).1
    exact ⟨i,same⟩
  let f : Fin d → Fin (p+1) := fun r=>Classical.choose (onP r)
  have realizes (r : Fin d) : P.vertex (f r)=a r := Classical.choose_spec (onP r)
  have injF : Function.Injective f := by
    intro r s same
    apply injectA
    exact (realizes r).symm.trans ((congrArg P.vertex same).trans (realizes s))
  obtain ⟨i,j,gap⟩ := select room roof f injF
  have different : i≠j := by intro same;subst j;unfold Gap at gap;omega
  obtain ⟨walk,simple,qLong,inside⟩ := safe (b i) (valid i).2.1 (b j) (valid j).2.1
    (fun same=>different (injectB same))
  let q := walk.length
  let Q : Path G.Adj (q+1) := RoutePathTransport.toIndexed walk simple
  have startQ : Q.vertex ⟨0,by omega⟩=b i := walk.getVert_zero
  have endQ : Q.vertex ⟨q,by omega⟩=b j := walk.getVert_length
  have contained (t : Fin (q+1)) : Q.vertex t∈B :=
    inside _ (walk.getVert_mem_support _)
  have apart (r : Fin (p+1)) (s : Fin (q+1)) : P.vertex r≠Q.vertex s :=
    fun same=>outside r (same.symm ▸ contained s)
  have cleanP (r : Fin d) (t : Fin (length r+1)) (s : Fin (p+1))
      (same : (paths r).vertex t=P.vertex s) : (paths r).vertex t=P.vertex (f r) := by
    have member : (paths r).vertex t∈A := by
      rw [same]
      exact Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩
    exact ((valid r).2.2.2.2.1 t member).trans (realizes r).symm
  have cleanFirst (t : Fin (length i+1)) (s : Fin (q+1))
      (same : (paths i).vertex t=Q.vertex s) : (paths i).vertex t=Q.vertex ⟨0,by omega⟩ :=
    ((valid i).2.2.2.2.2 t (same.symm ▸ contained s)).trans startQ.symm
  have cleanLast (t : Fin (length j+1)) (s : Fin (q+1))
      (same : (paths j).vertex t=Q.vertex s) : (paths j).vertex t=Q.vertex ⟨q,by omega⟩ :=
    ((valid j).2.2.2.2.2 t (same.symm ▸ contained s)).trans endQ.symm
  obtain ⟨n,routeLong,R,cross,enter,leave⟩ := OddFourRoutes.from_two_routes
    (fun _ _ edge=>edge.symm) P Q apart (f i) (f j) ⟨0,by omega⟩ ⟨q,by omega⟩
    (paths i) (paths j) ((valid i).2.2.1.trans (realizes i).symm)
    ((valid i).2.2.2.1.trans startQ.symm) ((valid j).2.2.1.trans (realizes j).symm)
    ((valid j).2.2.2.1.trans endQ.symm) (cleanP i) (cleanP j)
    cleanFirst cleanLast (disjoint i j different) (Or.inl (by simpa using qLong))
  exact ⟨f i,f j,gap,n,routeLong,R,cross,enter,leave⟩



theorem route {V : Type u} [Fintype V] {p δ : Nat}
    (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (minimum : ∀ v,δ≤degree G.Adj v) (absent : ¬Extends P)
    (network : ∀ D : Set V,D.ncard<6 → (G.induce Dᶜ).Connected)
    (stock : 10≤δ) (long : 3≤p) (roof : p≤12) :
    (∃ i j : Fin (p+1),Gap p i.val j.val ∧
      ∃ q : Nat,4≤q ∧ ∃ Q : Path G.Adj (q+1),(∀ a b,P.vertex a≠Q.vertex b) ∧
      G.Adj (P.vertex i) (Q.vertex 0) ∧ G.Adj (Q.vertex (Fin.last q)) (P.vertex j)) ∨
    (∀ v : Outside P,Nat.card {z : Outside P //
      (GraphPathComponents.outsideGraph G P).Reachable v z}≤2) := by
  classical
  rcases C38ExteriorThreshold5.high_core_or_small_components (threshold:=6)
      G minimum P (by omega) absent with ⟨⟨point⟩,high⟩|small
  · let X:=EvenExteriorThreshold.High P 6
    let H:=(GraphPathComponents.outsideGraph G P).induce X
    let f : H →g G := ⟨fun v=>v.val.val,fun h=>h⟩
    obtain ⟨B,large,members,safe⟩:=support G H f
      (fun _ _ h=>Subtype.ext (Subtype.ext h)) point high
    apply Or.inl
    apply route_from_safe_support G (fun S h=>network S (by unfold width at h;split_ifs at h<;>omega))
      P B _ safe (by unfold width;split_ifs<;>omega) long roof
    intro k member
    obtain ⟨z,same⟩:=members _ member
    exact z.val.property k same.symm
  exact Or.inr small

#print axioms route
end Erdos556External.C15Departure
