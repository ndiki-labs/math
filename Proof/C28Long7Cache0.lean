module
import all C28LongNumeric
import all C28LongCover
import all C28Q7Pressure

namespace Erdos556External.TeamC28Long7
open C28LongRuleData C28LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

private def r0 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩]⟩
private theorem ready0 : r0.valid (C28ChordBounds.chord 10141282173668590862233499860994)=true :=
  C28LongCover.complete r0 (C28ChordBounds.chord 10141282173668590862233499860994) (by decide +kernel) (C28LongCover.check_sound r0 (by decide +kernel))
theorem value0 : Target.{u} 7 10141282173668590862233499860994 10141436917354102162753256161350 :=
  C28LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
theorem value24 : Target.{u} 7 10141282173668590862233499861122 10141436917354102162684536684742 :=
  C28LongNumeric.leaf r0 (by decide) (by decide) ready0 (by decide +kernel) (by decide +kernel)
private def r1 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(0,2),31763665536⟩,⟨(1,2),31763671056⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(1,3),1985229328,1,3⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩]⟩
private theorem ready1 : r1.valid (C28ChordBounds.chord 10141282173668590862233500385282)=true :=
  C28LongCover.complete r1 (C28ChordBounds.chord 10141282173668590862233500385282) (by decide +kernel) (C28LongCover.check_sound r1 (by decide +kernel))
theorem value1 : Target.{u} 7 10141282173668590862233500385282 10141436917354102162684537208902 :=
  C28LongNumeric.leaf r1 (by decide) (by decide) ready1 (by decide +kernel) (by decide +kernel)
theorem value27 : Target.{u} 7 10141282173668590862233500385410 10141436917354102162684537209026 :=
  C28LongNumeric.leaf r1 (by decide) (by decide) ready1 (by decide +kernel) (by decide +kernel)
private def r2 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,5),31767806736⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,6),1985225488,3,6⟩],[]⟩,⟨[⟨(3,6),1985229328,3,6⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩],[]⟩]⟩
private theorem ready2 : r2.valid (C28ChordBounds.chord 10141282173668590862302219862018)=true :=
  C28LongCover.complete r2 (C28ChordBounds.chord 10141282173668590862302219862018) (by decide +kernel) (C28LongCover.check_sound r2 (by decide +kernel))
theorem value2 : Target.{u} 7 10141282173668590862302219862018 10141436917354102162753256685638 :=
  C28LongNumeric.leaf r2 (by decide) (by decide) ready2 (by decide +kernel) (by decide +kernel)
theorem value29 : Target.{u} 7 10141282173668590862302219862146 10141436917354102162753256685766 :=
  C28LongNumeric.leaf r2 (by decide) (by decide) ready2 (by decide +kernel) (by decide +kernel)
private def r3 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,6),31229227536⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩]⟩
private theorem ready3 : r3.valid (C28ChordBounds.chord 10141282176029774103668322467842)=true :=
  C28LongCover.complete r3 (C28ChordBounds.chord 10141282176029774103668322467842) (by decide +kernel) (C28LongCover.check_sound r3 (by decide +kernel))
theorem value3 : Target.{u} 7 10141282176029774103668322467842 10141436919715285404188078768134 :=
  C28LongNumeric.leaf r3 (by decide) (by decide) ready3 (by decide +kernel) (by decide +kernel)
theorem value30 : Target.{u} 7 10141282176029774103668322467970 10141436919715276396988824027270 :=
  C28LongNumeric.leaf r3 (by decide) (by decide) ready3 (by decide +kernel) (by decide +kernel)
private def r4 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,5),31191041376⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(1,3),(2,4),2,508225009680⟩]⟩,⟨[⟨(1,4),1985229328,1,4⟩,⟨(2,5),1985229328,2,5⟩,⟨(3,5),1985229328,3,5⟩],[⟨(1,4),(2,5),2,508301625360⟩,⟨(1,4),(3,5),2,500382799200⟩,⟨(2,5),(3,5),1,31198642704⟩]⟩]⟩
private theorem ready4 : r4.valid (C28ChordBounds.chord 10141282176029774103668322467906)=true :=
  C28LongCover.complete r4 (C28ChordBounds.chord 10141282176029774103668322467906) (by decide +kernel) (C28LongCover.check_sound r4 (by decide +kernel))
theorem value4 : Target.{u} 7 10141282176029774103668322467906 10141436919715285404188078768198 :=
  C28LongNumeric.leaf r4 (by decide) (by decide) ready4 (by decide +kernel) (by decide +kernel)
theorem value32 : Target.{u} 7 10141282176029774103668322468034 10141436919715285404188078768326 :=
  C28LongNumeric.leaf r4 (by decide) (by decide) ready4 (by decide +kernel) (by decide +kernel)
theorem value40 : Target.{u} 7 10141282176029774103668322468066 10141436918534684776271412723942 :=
  C28LongNumeric.leaf r4 (by decide) (by decide) ready4 (by decide +kernel) (by decide +kernel)
private def r5 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,6),31229223696⟩,⟨(3,4),31764001296⟩,⟨(3,6),31229227536⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,5),1985229328,2,5⟩,⟨(3,5),1985229328,3,5⟩,⟨(4,6),1985229328,4,6⟩],[⟨(2,5),(3,5),1,31198642704⟩,⟨(2,5),(4,6),2,509294945040⟩,⟨(3,5),(4,6),2,509294948880⟩]⟩]⟩
private theorem ready5 : r5.valid (C28ChordBounds.chord 10141282176029774103668322992130)=true :=
  C28LongCover.complete r5 (C28ChordBounds.chord 10141282176029774103668322992130) (by decide +kernel) (C28LongCover.check_sound r5 (by decide +kernel))
theorem value5 : Target.{u} 7 10141282176029774103668322992130 10141436919715285404188079292486 :=
  C28LongNumeric.leaf r5 (by decide) (by decide) ready5 (by decide +kernel) (by decide +kernel)
theorem value33 : Target.{u} 7 10141282176029774103668322992258 10141436919715285404188079292614 :=
  C28LongNumeric.leaf r5 (by decide) (by decide) ready5 (by decide +kernel) (by decide +kernel)
private def r6 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,6),31810794576⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩]⟩
private theorem ready6 : r6.valid (C28ChordBounds.chord 10141282173668590862233499861026)=true :=
  C28LongCover.complete r6 (C28ChordBounds.chord 10141282173668590862233499861026) (by decide +kernel) (C28LongCover.check_sound r6 (by decide +kernel))
theorem value6 : Target.{u} 7 10141282173668590862233499861026 10141436916173510542035844857958 :=
  C28LongNumeric.leaf r6 (by decide) (by decide) ready6 (by decide +kernel) (by decide +kernel)
theorem value34 : Target.{u} 7 10141282173668590862233499861154 10141436916173510542035844858082 :=
  C28LongNumeric.leaf r6 (by decide) (by decide) ready6 (by decide +kernel) (by decide +kernel)
private def r7 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,6),31810794576⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,6),31229227536⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩]⟩
private theorem ready7 : r7.valid (C28ChordBounds.chord 10141282176029774103668322467874)=true :=
  C28LongCover.complete r7 (C28ChordBounds.chord 10141282176029774103668322467874) (by decide +kernel) (C28LongCover.check_sound r7 (by decide +kernel))
theorem value7 : Target.{u} 7 10141282176029774103668322467874 10141436918534684776271412723814 :=
  C28LongNumeric.leaf r7 (by decide) (by decide) ready7 (by decide +kernel) (by decide +kernel)
theorem value39 : Target.{u} 7 10141282176029774103668322468002 10141436918534684776271412723878 :=
  C28LongNumeric.leaf r7 (by decide) (by decide) ready7 (by decide +kernel) (by decide +kernel)
private def r8 : Rule 7 := ⟨1,1985229328,5,410401,1,6,[⟨(1,2),31763671056⟩,⟨(1,6),31810794576⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(2,6),31194513936⟩,⟨(3,4),31764001296⟩,⟨(3,6),31229227536⟩,⟨(4,6),31814136336⟩],[⟨[⟨(1,3),1985229328,1,3⟩],[]⟩,⟨[⟨(1,4),1985229328,1,4⟩],[]⟩]⟩
private theorem ready8 : r8.valid (C28ChordBounds.chord 10141282176029783110867577208866)=true :=
  C28LongCover.complete r8 (C28ChordBounds.chord 10141282176029783110867577208866) (by decide +kernel) (C28LongCover.check_sound r8 (by decide +kernel))
theorem value8 : Target.{u} 7 10141282176029783110867577208866 10141436918534693783470667464806 :=
  C28LongNumeric.leaf r8 (by decide) (by decide) ready8 (by decide +kernel) (by decide +kernel)
theorem value41 : Target.{u} 7 10141282176029783110867577208994 10141436918534693783470667464934 :=
  C28LongNumeric.leaf r8 (by decide) (by decide) ready8 (by decide +kernel) (by decide +kernel)
private def r9 : Rule 7 := ⟨1,1985229328,5,410401,1,6,[⟨(1,2),31763671056⟩,⟨(1,6),31810794576⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,6),31811777616⟩,⟨(3,4),31764001296⟩],[⟨[⟨(1,3),1985229328,1,3⟩],[]⟩,⟨[⟨(1,4),1985229328,1,4⟩,⟨(3,6),1985229328,3,6⟩],[⟨(1,4),(3,6),2,509274588240⟩]⟩,⟨[⟨(4,6),1985229328,4,6⟩],[]⟩]⟩
private theorem ready9 : r9.valid (C28ChordBounds.chord 10141282173668590862233500385314)=true :=
  C28LongCover.complete r9 (C28ChordBounds.chord 10141282173668590862233500385314) (by decide +kernel) (C28LongCover.check_sound r9 (by decide +kernel))
theorem value9 : Target.{u} 7 10141282173668590862233500385314 10141436918534693783470667989094 :=
  C28LongNumeric.leaf r9 (by decide) (by decide) ready9 (by decide +kernel) (by decide +kernel)
theorem value42 : Target.{u} 7 10141282173668590862233500385442 10141436918534693783470667989222 :=
  C28LongNumeric.leaf r9 (by decide) (by decide) ready9 (by decide +kernel) (by decide +kernel)
private def r10 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,5),31745775696⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,5),31748272656⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(1,3),(2,4),2,508225009680⟩]⟩,⟨[⟨(1,4),1985229328,1,4⟩,⟨(2,5),1985229328,2,5⟩],[⟨(1,4),(2,5),2,508301625360⟩]⟩]⟩
private theorem ready10 : r10.valid (C28ChordBounds.chord 10141282174849182482950911164450)=true :=
  C28LongCover.complete r10 (C28ChordBounds.chord 10141282174849182482950911164450) (by decide +kernel) (C28LongCover.check_sound r10 (by decide +kernel))
theorem value10 : Target.{u} 7 10141282174849182482950911164450 10141436919715285404188079292518 :=
  C28LongNumeric.leaf r10 (by decide) (by decide) ready10 (by decide +kernel) (by decide +kernel)
theorem value43 : Target.{u} 7 10141282174849182482950911164578 10141436919715285404188079292646 :=
  C28LongNumeric.leaf r10 (by decide) (by decide) ready10 (by decide +kernel) (by decide +kernel)
private def r11 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,6),30656522256⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩]⟩
private theorem ready11 : r11.valid (C28ChordBounds.chord 10141282173668590862783255674882)=true :=
  C28LongCover.complete r11 (C28ChordBounds.chord 10141282173668590862783255674882) (by decide +kernel) (C28LongCover.check_sound r11 (by decide +kernel))
theorem value11 : Target.{u} 7 10141282173668590862783255674882 10141436916173510542585600671814 :=
  C28LongNumeric.leaf r11 (by decide) (by decide) ready11 (by decide +kernel) (by decide +kernel)
theorem value14 : Target.{u} 7 10141282173668590862783255674914 10141436916173510542585600671842 :=
  C28LongNumeric.leaf r11 (by decide) (by decide) ready11 (by decide +kernel) (by decide +kernel)
theorem value44 : Target.{u} 7 10141282173668590862783255675010 10141436916173510542585600671938 :=
  C28LongNumeric.leaf r11 (by decide) (by decide) ready11 (by decide +kernel) (by decide +kernel)
theorem value52 : Target.{u} 7 10141282173668590862783255675042 10141282173668599870051238281442 :=
  C28LongNumeric.leaf r11 (by decide) (by decide) ready11 (by decide +kernel) (by decide +kernel)
private def r12 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,6),30656522256⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,6),31229227536⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩]⟩
private theorem ready12 : r12.valid (C28ChordBounds.chord 10141282176029774104218078281730)=true :=
  C28LongCover.complete r12 (C28ChordBounds.chord 10141282176029774104218078281730) (by decide +kernel) (C28LongCover.check_sound r12 (by decide +kernel))
theorem value12 : Target.{u} 7 10141282176029774104218078281730 10141436918534684776821168537670 :=
  C28LongNumeric.leaf r12 (by decide) (by decide) ready12 (by decide +kernel) (by decide +kernel)
theorem value19 : Target.{u} 7 10141282176029774104218078281762 10141436918534684776821168537638 :=
  C28LongNumeric.leaf r12 (by decide) (by decide) ready12 (by decide +kernel) (by decide +kernel)
theorem value49 : Target.{u} 7 10141282176029774104218078281858 10141436918534684776821168537734 :=
  C28LongNumeric.leaf r12 (by decide) (by decide) ready12 (by decide +kernel) (by decide +kernel)
theorem value61 : Target.{u} 7 10141282176029774104218078281890 10141436918534684776752449061030 :=
  C28LongNumeric.leaf r12 (by decide) (by decide) ready12 (by decide +kernel) (by decide +kernel)
private def r13 : Rule 7 := ⟨1,1985229328,5,410401,1,6,[⟨(1,2),31763671056⟩,⟨(1,6),30656522256⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(2,6),31194513936⟩,⟨(3,4),31764001296⟩,⟨(3,6),31229227536⟩,⟨(4,6),31814136336⟩],[⟨[⟨(1,3),1985229328,1,3⟩],[]⟩,⟨[⟨(1,4),1985229328,1,4⟩],[]⟩]⟩
private theorem ready13 : r13.valid (C28ChordBounds.chord 10141282176029783111417333022722)=true :=
  C28LongCover.complete r13 (C28ChordBounds.chord 10141282176029783111417333022722) (by decide +kernel) (C28LongCover.check_sound r13 (by decide +kernel))
theorem value13 : Target.{u} 7 10141282176029783111417333022722 10141436918534693784020423278662 :=
  C28LongNumeric.leaf r13 (by decide) (by decide) ready13 (by decide +kernel) (by decide +kernel)
theorem value51 : Target.{u} 7 10141282176029783111417333022850 10141436918534693784020423278790 :=
  C28LongNumeric.leaf r13 (by decide) (by decide) ready13 (by decide +kernel) (by decide +kernel)
private def r15 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,6),30656522256⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩]⟩
private theorem ready15 : r15.valid (C28ChordBounds.chord 10141282173668590862783255674886)=true :=
  C28LongCover.complete r15 (C28ChordBounds.chord 10141282173668590862783255674886) (by decide +kernel) (C28LongCover.check_sound r15 (by decide +kernel))
theorem value15 : Target.{u} 7 10141282173668590862783255674918 10141282173668599870051238281318 :=
  C28LongNumeric.leaf r15 (by decide) (by decide) ready15 (by decide +kernel) (by decide +kernel)
theorem value45 : Target.{u} 7 10141282173668590862783255675014 10141282173668599870051238281414 :=
  C28LongNumeric.leaf r15 (by decide) (by decide) ready15 (by decide +kernel) (by decide +kernel)
theorem value56 : Target.{u} 7 10141282173668590862783255675046 10141436916173501535386337542374 :=
  C28LongNumeric.leaf r15 (by decide) (by decide) ready15 (by decide +kernel) (by decide +kernel)
private def r16 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,6),30656522256⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready16 : r16.valid (C28ChordBounds.chord 10141436916173501535317618065414)=true :=
  C28LongCover.complete r16 (C28ChordBounds.chord 10141436916173501535317618065414) (by decide +kernel) (C28LongCover.check_sound r16 (by decide +kernel))
theorem value16 : Target.{u} 7 10141436916173501535317618065446 10141436916173510542516881195110 :=
  C28LongNumeric.leaf r16 (by decide) (by decide) ready16 (by decide +kernel) (by decide +kernel)
theorem value46 : Target.{u} 7 10141436916173501535317618065542 10141436916173510542516881195206 :=
  C28LongNumeric.leaf r16 (by decide) (by decide) ready16 (by decide +kernel) (by decide +kernel)
end Erdos556External.TeamC28Long7
