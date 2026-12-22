module
import all Erdos556External.EvenPaidNumerics
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private paid profile certificate for the half-length 42. -/
namespace Erdos556External.EvenPaidProfileData42

open Erdos556External.Even47Numerics (order pairs)
open Erdos556External.EvenPaidNumerics
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<167 then
    if s<83 then
      if s<41 then
        if s<20 then
          if s<10 then
            if s<5 then
              if s<2 then
                0+0*(s-0)
              else
                if s<3 then
                  1
                else
                  3+3*(s-3)
            else
              if s<7 then
                10+5*(s-5)
              else
                if s<8 then
                  21
                else
                  28+8*(s-8)
          else
            if s<15 then
              if s<12 then
                45+10*(s-10)
              else
                if s<13 then
                  66
                else
                  78+13*(s-13)
            else
              if s<17 then
                105+15*(s-15)
              else
                if s<18 then
                  136
                else
                  153+18*(s-18)
        else
          if s<30 then
            if s<25 then
              if s<22 then
                190+20*(s-20)
              else
                if s<23 then
                  231
                else
                  253+23*(s-23)
            else
              if s<27 then
                300+25*(s-25)
              else
                if s<28 then
                  351
                else
                  378+28*(s-28)
          else
            if s<35 then
              if s<32 then
                435+30*(s-30)
              else
                if s<33 then
                  496
                else
                  528+33*(s-33)
            else
              if s<38 then
                if s<36 then
                  595
                else
                  630+36*(s-36)
              else
                if s<39 then
                  703
                else
                  741+39*(s-39)
      else
        if s<62 then
          if s<51 then
            if s<46 then
              if s<43 then
                820+41*(s-41)
              else
                if s<44 then
                  903
                else
                  946+44*(s-44)
            else
              if s<48 then
                1035+46*(s-46)
              else
                if s<49 then
                  1128
                else
                  1176+49*(s-49)
          else
            if s<56 then
              if s<53 then
                1275+51*(s-51)
              else
                if s<54 then
                  1378
                else
                  1431+54*(s-54)
            else
              if s<59 then
                if s<57 then
                  1540
                else
                  1596+57*(s-57)
              else
                if s<60 then
                  1711
                else
                  1770+60*(s-60)
        else
          if s<72 then
            if s<67 then
              if s<64 then
                1891+62*(s-62)
              else
                if s<65 then
                  2016
                else
                  2080+65*(s-65)
            else
              if s<69 then
                2211+67*(s-67)
              else
                if s<70 then
                  2346
                else
                  2415+70*(s-70)
          else
            if s<77 then
              if s<74 then
                2556+72*(s-72)
              else
                if s<75 then
                  2701
                else
                  2775+75*(s-75)
            else
              if s<80 then
                if s<78 then
                  2926
                else
                  3003+78*(s-78)
              else
                if s<81 then
                  3160
                else
                  3240+81*(s-81)
    else
      if s<125 then
        if s<104 then
          if s<93 then
            if s<88 then
              if s<85 then
                3403+1*(s-83)
              else
                if s<86 then
                  3406
                else
                  3409+4*(s-86)
            else
              if s<90 then
                3418+6*(s-88)
              else
                if s<91 then
                  3431
                else
                  3439+9*(s-91)
          else
            if s<98 then
              if s<95 then
                3458+11*(s-93)
              else
                if s<96 then
                  3481
                else
                  3494+14*(s-96)
            else
              if s<101 then
                if s<99 then
                  3523
                else
                  3539+17*(s-99)
              else
                if s<102 then
                  3574
                else
                  3593+20*(s-102)
        else
          if s<114 then
            if s<109 then
              if s<106 then
                3634+22*(s-104)
              else
                if s<107 then
                  3679
                else
                  3703+25*(s-107)
            else
              if s<111 then
                3754+27*(s-109)
              else
                if s<112 then
                  3809
                else
                  3838+30*(s-112)
          else
            if s<119 then
              if s<116 then
                3899+32*(s-114)
              else
                if s<117 then
                  3964
                else
                  3998+35*(s-117)
            else
              if s<122 then
                if s<120 then
                  4069
                else
                  4106+38*(s-120)
              else
                if s<123 then
                  4183
                else
                  4223+41*(s-123)
      else
        if s<146 then
          if s<135 then
            if s<130 then
              if s<127 then
                4306+43*(s-125)
              else
                if s<128 then
                  4393
                else
                  4438+46*(s-128)
            else
              if s<132 then
                4531+48*(s-130)
              else
                if s<133 then
                  4628
                else
                  4678+51*(s-133)
          else
            if s<140 then
              if s<137 then
                4781+53*(s-135)
              else
                if s<138 then
                  4888
                else
                  4943+56*(s-138)
            else
              if s<143 then
                if s<141 then
                  5056
                else
                  5114+59*(s-141)
              else
                if s<144 then
                  5233
                else
                  5294+62*(s-144)
        else
          if s<156 then
            if s<151 then
              if s<148 then
                5419+64*(s-146)
              else
                if s<149 then
                  5548
                else
                  5614+67*(s-149)
            else
              if s<153 then
                5749+69*(s-151)
              else
                if s<154 then
                  5888
                else
                  5959+72*(s-154)
          else
            if s<161 then
              if s<158 then
                6104+74*(s-156)
              else
                if s<159 then
                  6253
                else
                  6329+77*(s-159)
            else
              if s<164 then
                if s<162 then
                  6484
                else
                  6563+80*(s-162)
              else
                if s<165 then
                  6724
                else
                  6806+83*(s-165)
  else
    if s<250 then
      if s<208 then
        if s<187 then
          if s<177 then
            if s<172 then
              if s<169 then
                7069+47*(s-167)
              else
                7164+48*(s-169)
            else
              7308+49*(s-172)
          else
            if s<182 then
              if s<179 then
                7554+50*(s-177)
              else
                if s<180 then
                  7654
                else
                  7704+51*(s-180)
            else
              if s<184 then
                7806+51*(s-182)
              else
                7908+52*(s-184)
        else
          if s<197 then
            if s<192 then
              if s<189 then
                8064+52*(s-187)
              else
                8169+53*(s-189)
            else
              8328+54*(s-192)
          else
            if s<202 then
              if s<199 then
                8599+55*(s-197)
              else
                if s<200 then
                  8709
                else
                  8764+56*(s-200)
            else
              if s<205 then
                8876+56*(s-202)
              else
                9045+57*(s-205)
      else
        if s<229 then
          if s<218 then
            if s<213 then
              9216+58*(s-208)
            else
              if s<215 then
                9507+59*(s-213)
              else
                if s<216 then
                  9625
                else
                  9684+60*(s-216)
          else
            if s<223 then
              if s<220 then
                9804+60*(s-218)
              else
                9924+61*(s-220)
            else
              if s<226 then
                if s<224 then
                  10107
                else
                  10168+62*(s-224)
              else
                if s<227 then
                  10292
                else
                  10354+70*(s-227)
        else
          if s<239 then
            if s<234 then
              if s<231 then
                10487+63*(s-229)
              else
                if s<232 then
                  10613
                else
                  10676+64*(s-232)
            else
              if s<236 then
                10804+64*(s-234)
              else
                10932+65*(s-236)
          else
            if s<244 then
              if s<241 then
                11127+65*(s-239)
              else
                11258+66*(s-241)
            else
              if s<247 then
                11456+67*(s-244)
              else
                if s<248 then
                  11657
                else
                  11724+68*(s-248)
    else
      if s<292 then
        if s<271 then
          if s<260 then
            if s<255 then
              if s<252 then
                11860+68*(s-250)
              else
                11996+69*(s-252)
            else
              if s<257 then
                12203+69*(s-255)
              else
                12342+70*(s-257)
          else
            if s<265 then
              12552+71*(s-260)
            else
              if s<268 then
                12908+72*(s-265)
              else
                13124+73*(s-268)
        else
          if s<281 then
            if s<276 then
              if s<273 then
                13343+73*(s-271)
              else
                13490+74*(s-273)
            else
              13712+75*(s-276)
          else
            if s<286 then
              if s<283 then
                14088+76*(s-281)
              else
                if s<284 then
                  14240
                else
                  14316+77*(s-284)
            else
              if s<289 then
                14470+77*(s-286)
              else
                14702+78*(s-289)
      else
        if s<313 then
          if s<302 then
            if s<297 then
              14936+79*(s-292)
            else
              if s<299 then
                15332+80*(s-297)
              else
                if s<300 then
                  15492
                else
                  15572+81*(s-300)
          else
            if s<307 then
              if s<304 then
                15734+81*(s-302)
              else
                15896+82*(s-304)
            else
              if s<310 then
                if s<308 then
                  16142
                else
                  16224+83*(s-308)
              else
                16390+83*(s-310)
        else
          if s<323 then
            if s<318 then
              if s<315 then
                16640+84*(s-313)
              else
                if s<316 then
                  16808
                else
                  16892+85*(s-316)
            else
              if s<320 then
                17062+85*(s-318)
              else
                17232+86*(s-320)
          else
            if s<328 then
              if s<325 then
                17490+86*(s-323)
              else
                17663+87*(s-325)
            else
              if s<331 then
                17924+88*(s-328)
              else
                if s<332 then
                  18188
                else
                  18276+89*(s-332)

private theorem slice_0 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 21=true := by decide +kernel

private theorem slice_22 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 22=true := by decide +kernel

private theorem slice_23 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 23=true := by decide +kernel

private theorem slice_24 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 24=true := by decide +kernel

private theorem slice_25 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 25=true := by decide +kernel

private theorem slice_26 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 26=true := by decide +kernel

private theorem slice_27 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 27=true := by decide +kernel

private theorem slice_28 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 28=true := by decide +kernel

private theorem slice_29 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 29=true := by decide +kernel

private theorem slice_30 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 30=true := by decide +kernel

private theorem slice_31 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 31=true := by decide +kernel

private theorem slice_32 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 32=true := by decide +kernel

private theorem slice_33 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 33=true := by decide +kernel

private theorem slice_34 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 34=true := by decide +kernel

private theorem slice_35 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 35=true := by decide +kernel

private theorem slice_36 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 36=true := by decide +kernel

private theorem slice_37 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 37=true := by decide +kernel

private theorem slice_38 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 38=true := by decide +kernel

private theorem slice_39 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 39=true := by decide +kernel

private theorem slice_40 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 40=true := by decide +kernel

private theorem slice_41 :
    FiniteBooleanRows.slice 334 8 (row 42 values) 41=true := by decide +kernel

private theorem rows : (List.range (order 42+1)).all (row 42 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 8) (by decide)
  intro i within
  change i<42 at within
  have alternatives : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨
    i=28 ∨ i=29 ∨ i=30 ∨ i=31 ∨ i=32 ∨ i=33 ∨ i=34 ∨ i=35 ∨ i=36 ∨ i=37 ∨ i=38 ∨ i=39 ∨ i=40 ∨
    i=41 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact slice_0
  · exact slice_1
  · exact slice_2
  · exact slice_3
  · exact slice_4
  · exact slice_5
  · exact slice_6
  · exact slice_7
  · exact slice_8
  · exact slice_9
  · exact slice_10
  · exact slice_11
  · exact slice_12
  · exact slice_13
  · exact slice_14
  · exact slice_15
  · exact slice_16
  · exact slice_17
  · exact slice_18
  · exact slice_19
  · exact slice_20
  · exact slice_21
  · exact slice_22
  · exact slice_23
  · exact slice_24
  · exact slice_25
  · exact slice_26
  · exact slice_27
  · exact slice_28
  · exact slice_29
  · exact slice_30
  · exact slice_31
  · exact slice_32
  · exact slice_33
  · exact slice_34
  · exact slice_35
  · exact slice_36
  · exact slice_37
  · exact slice_38
  · exact slice_39
  · exact slice_40
  · exact slice_41

theorem profile : Nonempty (Profile 42) :=
  profile_from_rows 42 (by decide) values rows (by decide +kernel)

#print axioms profile

end Erdos556External.EvenPaidProfileData42
