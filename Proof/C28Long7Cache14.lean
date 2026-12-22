module
import all C28LongNumeric
import all C28LongCover
import all C28Q7Pressure

namespace Erdos556External.TeamC28Long7
open C28LongRuleData C28LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

private def r405 : Rule 7 := ⟨1,1985229328,5,414769,1,6,[⟨(1,3),31763609616⟩,⟨(1,5),31767733056⟩,⟨(1,6),31516074816⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,6),31516213776⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩],[⟨[⟨(1,4),1985229328,1,4⟩],[]⟩]⟩
private theorem ready405 : r405.valid (C28ChordBounds.chord 10141436916173501534836581728274)=true :=
  C28LongCover.complete r405 (C28ChordBounds.chord 10141436916173501534836581728274) (by decide +kernel) (C28LongCover.check_sound r405 (by decide +kernel))
theorem value405 : Target.{u} 7 10141436916173501534836581728274 10141436919715285404875278778622 :=
  C28LongNumeric.leaf r405 (by decide) (by decide) ready405 (by decide +kernel) (by decide +kernel)
private def r406 : Rule 7 := ⟨1,1985229328,5,414769,1,6,[⟨(1,3),31763609616⟩,⟨(1,4),31509923856⟩,⟨(1,5),31712368656⟩,⟨(1,6),31477360656⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,6),31516213776⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩],[]⟩
private theorem ready406 : r406.valid (C28ChordBounds.chord 10141436916173501535111459635202)=true :=
  C28LongCover.complete r406 (C28ChordBounds.chord 10141436916173501535111459635202) (by decide +kernel) (C28LongCover.check_sound r406 (by decide +kernel))
theorem value406 : Target.{u} 7 10141436916173501535111459635218 10141436919715285405150156685566 :=
  C28LongNumeric.leaf r406 (by decide) (by decide) ready406 (by decide +kernel) (by decide +kernel)
private def r407 : Rule 7 := ⟨1,1985229328,5,480305,1,7,[⟨(1,3),31763609616⟩,⟨(1,5),31728097296⟩,⟨(1,7),32231351616⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,7),32269222416⟩,⟨(4,5),31767933456⟩,⟨(4,7),32285012496⟩,⟨(5,7),32302645776⟩],[⟨[⟨(1,4),1985229328,1,4⟩],[]⟩]⟩
private theorem ready407 : r407.valid (C28ChordBounds.chord 10141282173668608876700728819730)=true :=
  C28LongCover.complete r407 (C28ChordBounds.chord 10141282173668608876700728819730) (by decide +kernel) (C28LongCover.check_sound r407 (by decide +kernel))
theorem value407 : Target.{u} 7 10141282173668608876700728819730 10141282177210392747014303777022 :=
  C28LongNumeric.leaf r407 (by decide) (by decide) ready407 (by decide +kernel) (by decide +kernel)
private def r408 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,4),31510906896⟩,⟨(1,5),31728097296⟩,⟨(2,3),31763694096⟩,⟨(2,4),31511052816⟩,⟨(2,5),31730270736⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(4,5),31767933456⟩],[]⟩
private theorem ready408 : r408.valid (C28ChordBounds.chord 10141436916173519549235091210242)=true :=
  C28LongCover.complete r408 (C28ChordBounds.chord 10141436916173519549235091210242) (by decide +kernel) (C28LongCover.check_sound r408 (by decide +kernel))
theorem value408 : Target.{u} 7 10141436916173519549235091210258 10141436919715303419548666167550 :=
  C28LongNumeric.leaf r408 (by decide) (by decide) ready408 (by decide +kernel) (by decide +kernel)
private def r409 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,5),31767736896⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,5),31767806736⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,4),1985229328,1,4⟩],[]⟩]⟩
private theorem ready409 : r409.valid (C28ChordBounds.chord 10141282173668590862302219862034)=true :=
  C28LongCover.complete r409 (C28ChordBounds.chord 10141282173668590862302219862034) (by decide +kernel) (C28LongCover.check_sound r409 (by decide +kernel))
theorem value409 : Target.{u} 7 10141282173668590862302219862034 10141436919715303419411223544058 :=
  C28LongNumeric.leaf r409 (by decide) (by decide) ready409 (by decide +kernel) (by decide +kernel)
private def r410 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,4),31763993376⟩,⟨(1,5),31767737376⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,5),31767806736⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(4,5),31767933456⟩],[]⟩
private theorem ready410 : r410.valid (C28ChordBounds.chord 10141282173668590862302219862022)=true :=
  C28LongCover.complete r410 (C28ChordBounds.chord 10141282173668590862302219862022) (by decide +kernel) (C28LongCover.check_sound r410 (by decide +kernel))
theorem value410 : Target.{u} 7 10141282173668590862302219862038 10141436919715303419411223544062 :=
  C28LongNumeric.leaf r410 (by decide) (by decide) ready410 (by decide +kernel) (by decide +kernel)
private def r411 : Rule 7 := ⟨1,1985229328,5,340496,0,5,[⟨(0,1),31763669376⟩,⟨(0,2),31763665536⟩,⟨(0,3),31763600256⟩,⟨(0,5),31695455616⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,5),31767736896⟩,⟨(2,3),31763694096⟩,⟨(2,5),31767806736⟩,⟨(3,5),31767872016⟩],[]⟩
private theorem ready411 : r411.valid (C28ChordBounds.chord 10141282173668590862302224056338)=true :=
  C28LongCover.complete r411 (C28ChordBounds.chord 10141282173668590862302224056338) (by decide +kernel) (C28LongCover.check_sound r411 (by decide +kernel))
theorem value411 : Target.{u} 7 10141282173668590862302224056338 10141436919715303419411227738366 :=
  C28LongNumeric.leaf r411 (by decide) (by decide) ready411 (by decide +kernel) (by decide +kernel)
private def r412 : Rule 7 := ⟨1,1985229328,6,6636321,1,6,[⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,4),31761582096⟩,⟨(1,5),31767736896⟩,⟨(1,6),31810856256⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,5),31767806736⟩,⟨(2,6),31812043536⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(4,6),31814132496⟩,⟨(5,6),31815119376⟩],[]⟩
private theorem ready412 : r412.valid (C28ChordBounds.chord 10141282173668590862439658815506)=true :=
  C28LongCover.complete r412 (C28ChordBounds.chord 10141282173668590862439658815506) (by decide +kernel) (C28LongCover.check_sound r412 (by decide +kernel))
theorem value412 : Target.{u} 7 10141282173668590862439658815506 10141436919715303419548666691838 :=
  C28LongNumeric.leaf r412 (by decide) (by decide) ready412 (by decide +kernel) (by decide +kernel)
private def r413 : Rule 7 := ⟨1,1985229328,6,6636321,1,6,[⟨(1,2),31763671056⟩,⟨(1,5),31767733056⟩,⟨(2,3),31763694096⟩,⟨(2,6),31811912976⟩,⟨(3,4),31764001296⟩,⟨(3,6),31812883776⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(1,3),(2,4),2,508225009680⟩]⟩,⟨[⟨(1,4),1985229328,1,4⟩,⟨(2,5),1985229328,2,5⟩],[⟨(1,4),(2,5),2,508301625360⟩]⟩,⟨[⟨(1,6),1985028928,4,6⟩,⟨(3,5),1985229328,3,5⟩],[⟨(1,6),(3,5),2,508972733760⟩]⟩,⟨[⟨(4,6),1985229328,4,6⟩],[]⟩]⟩
private theorem ready413 : r413.valid (C28ChordBounds.chord 10141282173668590862233501958162)=true :=
  C28LongCover.complete r413 (C28ChordBounds.chord 10141282173668590862233501958162) (by decide +kernel) (C28LongCover.check_sound r413 (by decide +kernel))
theorem value413 : Target.{u} 7 10141282173668590862233501958162 10141436919715303419273790882046 :=
  C28LongNumeric.leaf r413 (by decide) (by decide) ready413 (by decide +kernel) (by decide +kernel)
private def r414 : Rule 7 := ⟨1,1985028928,6,7754802,2,7,[⟨(1,2),31763671056⟩,⟨(1,3),31712613696⟩,⟨(1,5),31712368656⟩,⟨(1,7),32234677056⟩,⟨(2,3),31763694096⟩,⟨(2,6),31811912976⟩,⟨(3,5),31710348096⟩,⟨(3,6),31812883776⟩,⟨(3,7),32267133456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(1,6),1985028928,4,6⟩,⟨(2,5),1985229328,2,5⟩],[⟨(1,6),(2,5),2,508976243520⟩]⟩,⟨[⟨(2,7),1982022928,5,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready414 : r414.valid (C28ChordBounds.chord 10141282173668590862508379865106)=true :=
  C28LongCover.complete r414 (C28ChordBounds.chord 10141282173668590862508379865106) (by decide +kernel) (C28LongCover.check_sound r414 (by decide +kernel))
theorem value414 : Target.{u} 7 10141282173668590862508379865106 10141436919715303419548668788990 :=
  C28LongNumeric.leaf r414 (by decide) (by decide) ready414 (by decide +kernel) (by decide +kernel)
private def r415 : Rule 7 := ⟨1,1985229328,6,6636321,1,6,[⟨(1,2),31763671056⟩,⟨(1,5),31767733056⟩,⟨(1,6),30905230656⟩,⟨(2,3),31763694096⟩,⟨(2,6),30942855696⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(1,3),(2,4),2,508225009680⟩]⟩,⟨[⟨(1,4),1985229328,1,4⟩,⟨(2,5),1985229328,2,5⟩,⟨(3,6),1985229328,3,6⟩],[⟨(1,4),(2,5),2,508301625360⟩,⟨(1,4),(3,6),1,31027709968⟩,⟨(2,5),(3,6),2,509276946960⟩]⟩,⟨[⟨(3,5),1985229328,3,5⟩,⟨(4,6),1985229328,4,6⟩],[⟨(3,5),(4,6),2,509294948880⟩]⟩]⟩
private theorem ready415 : r415.valid (C28ChordBounds.chord 10141282173668626891030518824978)=true :=
  C28LongCover.complete r415 (C28ChordBounds.chord 10141282173668626891030518824978) (by decide +kernel) (C28LongCover.check_sound r415 (by decide +kernel))
theorem value415 : Target.{u} 7 10141282173668626891030518824978 10141436919715339448345687752958 :=
  C28LongNumeric.leaf r415 (by decide) (by decide) ready415 (by decide +kernel) (by decide +kernel)
end Erdos556External.TeamC28Long7
