#!/usr/bin/env python3
"""Tutor didáctico de deducción natural para lógica proposicional.
(c) 2026, Nino Guallart
Libre de distribuirse para uso educativo.
"""

from __future__ import annotations

import json
import re
import tkinter as tk
from dataclasses import dataclass
from pathlib import Path
from tkinter import filedialog, messagebox, simpledialog, ttk
from typing import Iterable


class FormulaError(ValueError):
    pass


@dataclass(frozen=True)
class Formula:
    op: str
    left: "Formula | None" = None
    right: "Formula | None" = None
    name: str = ""

    @staticmethod
    def atom(name: str) -> "Formula":
        return Formula("atom", name=name)

    def precedence(self) -> int:
        return {"imp": 1, "or": 2, "and": 3, "not": 4, "atom": 5, "bottom": 5}[self.op]

    def pretty(self, parent_prec: int = 0, right_child: bool = False) -> str:
        if self.op == "atom":
            return self.name
        if self.op == "bottom":
            return "⊥"
        if self.op == "not":
            assert self.left is not None
            inner = self.left.pretty(self.precedence())
            text = "¬" + inner
        else:
            assert self.left is not None and self.right is not None
            symbols = {"and": " ∧ ", "or": " ∨ ", "imp": " → "}
            # (A → B) → C necesita paréntesis; A → (B → C), no.
            left_prec = self.precedence() + 1 if self.op == "imp" else self.precedence()
            left = self.left.pretty(left_prec)
            # La implicación es asociativa a la derecha.
            right_prec = self.precedence() - 1 if self.op == "imp" else self.precedence()
            right = self.right.pretty(right_prec, True)
            text = left + symbols[self.op] + right
        need = self.precedence() < parent_prec
        if self.op == "imp" and right_child and self.precedence() == parent_prec:
            need = False
        return f"({text})" if need else text

    def source(self) -> str:
        if self.op == "atom":
            return self.name
        if self.op == "bottom":
            return "_|_"
        if self.op == "not":
            return f"~({self.left.source()})"
        symbol = {"and": "&", "or": "|", "imp": "->"}[self.op]
        return f"({self.left.source()}{symbol}{self.right.source()})"


TOKEN_RE = re.compile(r"\s*(->|[()&|~¬]|⊥|_\|_|[A-Za-z][A-Za-z0-9_]*)")


class FormulaParser:
    def __init__(self, text: str):
        self.text = text
        self.tokens: list[str] = []
        pos = 0
        while pos < len(text):
            match = TOKEN_RE.match(text, pos)
            if not match:
                raise FormulaError(f"Símbolo no reconocido cerca de: {text[pos:pos + 12]!r}")
            self.tokens.append(match.group(1))
            pos = match.end()
        self.index = 0

    def parse(self) -> Formula:
        if not self.tokens:
            raise FormulaError("La fórmula está vacía.")
        result = self.parse_implication()
        if self.index != len(self.tokens):
            raise FormulaError(f"No se esperaba {self.tokens[self.index]!r}.")
        return result

    def accept(self, token: str) -> bool:
        if self.index < len(self.tokens) and self.tokens[self.index] == token:
            self.index += 1
            return True
        return False

    def parse_implication(self) -> Formula:
        left = self.parse_or()
        if self.accept("->"):
            return Formula("imp", left, self.parse_implication())
        return left

    def parse_or(self) -> Formula:
        result = self.parse_and()
        while self.accept("|"):
            result = Formula("or", result, self.parse_and())
        return result

    def parse_and(self) -> Formula:
        result = self.parse_not()
        while self.accept("&"):
            result = Formula("and", result, self.parse_not())
        return result

    def parse_not(self) -> Formula:
        if self.accept("~") or self.accept("¬"):
            return Formula("not", self.parse_not())
        return self.parse_primary()

    def parse_primary(self) -> Formula:
        if self.accept("("):
            result = self.parse_implication()
            if not self.accept(")"):
                raise FormulaError("Falta un paréntesis de cierre.")
            return result
        if self.index >= len(self.tokens):
            raise FormulaError("La fórmula está incompleta.")
        token = self.tokens[self.index]
        if token in {"⊥", "_|_"}:
            self.index += 1
            return Formula("bottom")
        if re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", token):
            self.index += 1
            return Formula.atom(token)
        raise FormulaError(f"Se esperaba una letra proposicional, no {token!r}.")


def parse_formula(text: str) -> Formula:
    return FormulaParser(text.strip()).parse()


@dataclass
class ProofLine:
    number: int
    formula: Formula
    reason: str
    refs: tuple[int, ...]
    scope: tuple[int, ...]
    hypothesis: bool = False


@dataclass
class HypothesisFrame:
    scope_id: int
    opening_line: int
    formula: Formula


class RuleError(ValueError):
    pass


class ProofState:
    def __init__(self, premises: Iterable[Formula] = (), conclusion: Formula | None = None):
        self.premises = list(premises)
        self.conclusion = conclusion
        self.lines: list[ProofLine] = []
        self.frames: list[HypothesisFrame] = []
        self.next_scope_id = 1
        for formula in self.premises:
            self._append(formula, "Premisa")

    @property
    def scope(self) -> tuple[int, ...]:
        return tuple(frame.scope_id for frame in self.frames)

    def _append(self, formula: Formula, reason: str, refs: Iterable[int] = (),
                hypothesis: bool = False, scope: tuple[int, ...] | None = None) -> ProofLine:
        line = ProofLine(len(self.lines) + 1, formula, reason, tuple(refs),
                         self.scope if scope is None else scope, hypothesis)
        self.lines.append(line)
        return line

    def get(self, number: int, accessible: bool = True) -> ProofLine:
        if number < 1 or number > len(self.lines):
            raise RuleError(f"No existe la línea {number}.")
        line = self.lines[number - 1]
        if accessible and self.scope[:len(line.scope)] != line.scope:
            raise RuleError(f"La línea {number} pertenece a una hipótesis ya cerrada.")
        return line

    def introduce_and(self, a: int, b: int) -> ProofLine:
        la, lb = self.get(a), self.get(b)
        return self._append(Formula("and", la.formula, lb.formula), "I∧", (a, b))

    def eliminate_and(self, number: int, side: str) -> ProofLine:
        line = self.get(number)
        if line.formula.op != "and":
            raise RuleError("E∧ requiere una conjunción.")
        result = line.formula.left if side == "left" else line.formula.right
        assert result is not None
        return self._append(result, "E∧", (number,))

    def eliminate_imp(self, a: int, b: int) -> ProofLine:
        first, second = self.get(a), self.get(b)
        pairs = ((first, second), (second, first))
        for antecedent, implication in pairs:
            f = implication.formula
            if f.op == "imp" and f.left == antecedent.formula:
                assert f.right is not None
                return self._append(f.right, "E→", (antecedent.number, implication.number))
        raise RuleError("Se necesitan A y A → B con el mismo antecedente A.")

    def open_hypothesis(self, formula: Formula) -> ProofLine:
        scope_id = self.next_scope_id
        self.next_scope_id += 1
        parent_scope = self.scope
        # La línea de hipótesis pertenece al nuevo ámbito.
        frame = HypothesisFrame(scope_id, len(self.lines) + 1, formula)
        self.frames.append(frame)
        return self._append(formula, "Hip.", hypothesis=True, scope=parent_scope + (scope_id,))

    def introduce_imp(self, consequent_line: int) -> ProofLine:
        if not self.frames:
            raise RuleError("No hay ninguna hipótesis abierta.")
        consequent = self.get(consequent_line)
        frame = self.frames[-1]
        # Una línea de un ámbito exterior también puede ser la conclusión del
        # subargumento: la hipótesis descargada no tiene por qué utilizarse.
        self.frames.pop()
        return self._append(Formula("imp", frame.formula, consequent.formula), "I→",
                            (frame.opening_line, consequent_line))

    def contradiction(self, a: int, b: int) -> ProofLine:
        fa, fb = self.get(a).formula, self.get(b).formula
        opposite = (fa.op == "not" and fa.left == fb) or (fb.op == "not" and fb.left == fa)
        if not opposite:
            raise RuleError("Se necesitan A y ¬A para obtener ⊥.")
        return self._append(Formula("bottom"), "Contr.", (a, b))

    def introduce_not(self, bottom_line: int) -> ProofLine:
        if not self.frames:
            raise RuleError("No hay ninguna hipótesis abierta.")
        bottom = self.get(bottom_line)
        if bottom.formula.op != "bottom":
            raise RuleError("I¬ requiere una línea ⊥ dentro de la hipótesis.")
        frame = self.frames[-1]
        if frame.scope_id not in bottom.scope:
            raise RuleError("La contradicción no pertenece a la hipótesis actual.")
        self.frames.pop()
        return self._append(Formula("not", frame.formula), "I¬",
                            (frame.opening_line, bottom_line))

    def eliminate_not(self, number: int) -> ProofLine:
        line = self.get(number)
        f = line.formula
        if f.op != "not" or f.left is None or f.left.op != "not":
            raise RuleError("E¬ requiere una doble negación ¬¬A.")
        assert f.left.left is not None
        return self._append(f.left.left, "E¬", (number,))

    def introduce_or(self, number: int, formula: Formula, side: str) -> ProofLine:
        selected = self.get(number).formula
        result = Formula("or", formula, selected) if side == "left" else Formula("or", selected, formula)
        return self._append(result, "I∨", (number,))

    def eliminate_or(self, disjunction: int, imp1: int, imp2: int) -> ProofLine:
        disj = self.get(disjunction).formula
        first, second = self.get(imp1).formula, self.get(imp2).formula
        if disj.op != "or" or first.op != "imp" or second.op != "imp":
            raise RuleError("E∨ requiere A ∨ B, A → C y B → C.")
        assert disj.left and disj.right and first.left and first.right and second.left and second.right
        valid = ((first.left == disj.left and second.left == disj.right) or
                 (second.left == disj.left and first.left == disj.right))
        if not valid or first.right != second.right:
            raise RuleError("Las implicaciones deben partir de ambos disyuntos y llegar a la misma fórmula.")
        return self._append(first.right, "E∨", (disjunction, imp1, imp2))

    def modus_tollens(self, a: int, b: int) -> ProofLine:
        first, second = self.get(a), self.get(b)
        for implication, negated in ((first, second), (second, first)):
            f, n = implication.formula, negated.formula
            if f.op == "imp" and n.op == "not" and n.left == f.right:
                assert f.left is not None
                return self._append(Formula("not", f.left), "MT", (implication.number, negated.number))
        raise RuleError("MT requiere A → B y ¬B.")

    def disjunctive_syllogism(self, a: int, b: int) -> ProofLine:
        first, second = self.get(a), self.get(b)
        for disjunction, negated in ((first, second), (second, first)):
            d, n = disjunction.formula, negated.formula
            if d.op == "or" and n.op == "not":
                if n.left == d.left:
                    assert d.right is not None
                    return self._append(d.right, "SD", (disjunction.number, negated.number))
                if n.left == d.right:
                    assert d.left is not None
                    return self._append(d.left, "SD", (disjunction.number, negated.number))
        raise RuleError("SD requiere A ∨ B y la negación de uno de sus disyuntos.")

    def contraposition(self, number: int) -> ProofLine:
        line = self.get(number)
        f = line.formula
        if f.op != "imp":
            raise RuleError("Ctrp requiere una implicación A → B.")
        assert f.left is not None and f.right is not None
        result = Formula("imp", Formula("not", f.right), Formula("not", f.left))
        return self._append(result, "Ctrp", (number,))

    def duplication(self, number: int) -> ProofLine:
        line = self.get(number)
        return self._append(Formula("and", line.formula, line.formula), "Dup", (number,))

    def hypothetical_syllogism(self, a: int, b: int) -> ProofLine:
        first, second = self.get(a), self.get(b)
        for left_imp, right_imp in ((first, second), (second, first)):
            left, right = left_imp.formula, right_imp.formula
            if left.op == "imp" and right.op == "imp" and left.right == right.left:
                assert left.left is not None and right.right is not None
                return self._append(Formula("imp", left.left, right.right), "SH",
                                    (left_imp.number, right_imp.number))
        raise RuleError("SH requiere A → B y B → C.")

    def constructive_dilemma(self, disjunction: int, imp1: int, imp2: int) -> ProofLine:
        disj = self.get(disjunction).formula
        first, second = self.get(imp1).formula, self.get(imp2).formula
        if disj.op != "or" or first.op != "imp" or second.op != "imp":
            raise RuleError("DC requiere A ∨ B, A → C y B → D.")
        assert disj.left and disj.right and first.left and first.right and second.left and second.right
        if first.left == disj.left and second.left == disj.right:
            result = Formula("or", first.right, second.right)
        elif second.left == disj.left and first.left == disj.right:
            result = Formula("or", second.right, first.right)
        else:
            raise RuleError("Las implicaciones de DC deben partir de los dos disyuntos.")
        return self._append(result, "DC", (disjunction, imp1, imp2))

    def de_morgan(self, number: int) -> ProofLine:
        line = self.get(number)
        f = line.formula
        result: Formula | None = None
        if f.op == "not" and f.left and f.left.op in {"and", "or"}:
            inner = f.left
            assert inner.left and inner.right
            op = "or" if inner.op == "and" else "and"
            result = Formula(op, Formula("not", inner.left), Formula("not", inner.right))
        elif f.op in {"and", "or"} and f.left and f.right:
            if f.left.op == "not" and f.right.op == "not":
                assert f.left.left and f.right.left
                op = "or" if f.op == "and" else "and"
                result = Formula("not", Formula(op, f.left.left, f.right.left))
        if result is None:
            raise RuleError("DM requiere ¬(A ∧ B), ¬(A ∨ B), ¬A ∧ ¬B o ¬A ∨ ¬B.")
        return self._append(result, "DM", (number,))

    def export_import(self, number: int) -> ProofLine:
        line = self.get(number)
        f = line.formula
        if f.op == "imp" and f.left and f.left.op == "and" and f.right:
            assert f.left.left and f.left.right
            result = Formula("imp", f.left.left, Formula("imp", f.left.right, f.right))
        elif f.op == "imp" and f.left and f.right and f.right.op == "imp":
            assert f.right.left and f.right.right
            result = Formula("imp", Formula("and", f.left, f.right.left), f.right.right)
        else:
            raise RuleError("Exp requiere (A ∧ B) → C o A → (B → C).")
        return self._append(result, "Exp", (number,))

    def solved(self) -> bool:
        return bool(self.conclusion and not self.frames and any(
            line.formula == self.conclusion and line.scope == () for line in self.lines))

    def to_dict(self) -> dict:
        return {
            "premises": [f.source() for f in self.premises],
            "conclusion": self.conclusion.source() if self.conclusion else "",
            "lines": [{"formula": l.formula.source(), "reason": l.reason, "refs": l.refs,
                       "scope": l.scope, "hypothesis": l.hypothesis} for l in self.lines],
            "frames": [{"scope_id": f.scope_id, "opening_line": f.opening_line,
                        "formula": f.formula.source()} for f in self.frames],
            "next_scope_id": self.next_scope_id,
        }

    @classmethod
    def from_dict(cls, data: dict) -> "ProofState":
        state = cls([], parse_formula(data["conclusion"]))
        state.premises = [parse_formula(x) for x in data.get("premises", [])]
        state.lines = [ProofLine(i + 1, parse_formula(x["formula"]), x["reason"],
                                 tuple(x.get("refs", ())), tuple(x.get("scope", ())),
                                 x.get("hypothesis", False))
                       for i, x in enumerate(data.get("lines", []))]
        state.frames = [HypothesisFrame(x["scope_id"], x["opening_line"], parse_formula(x["formula"]))
                        for x in data.get("frames", [])]
        state.next_scope_id = data.get("next_scope_id", 1)
        return state


class NewExerciseDialog(simpledialog.Dialog):
    def body(self, master):
        ttk.Label(master, text="Premisas (una por línea; pueden quedar vacías):").grid(row=0, column=0, sticky="w")
        self.premises = tk.Text(master, width=55, height=7, font=("DejaVu Sans Mono", 11))
        self.premises.grid(row=1, column=0, pady=(4, 12))
        ttk.Label(master, text="Conclusión (exactamente una):").grid(row=2, column=0, sticky="w")
        self.conclusion = ttk.Entry(master, width=57, font=("DejaVu Sans Mono", 11))
        self.conclusion.grid(row=3, column=0, pady=(4, 8))
        return self.premises

    def validate(self):
        try:
            premises = [parse_formula(x) for x in self.premises.get("1.0", "end").splitlines() if x.strip()]
            conclusion = parse_formula(self.conclusion.get())
            self.result = (premises, conclusion)
            return True
        except FormulaError as exc:
            messagebox.showerror("Fórmula incorrecta", str(exc), parent=self)
            return False


class SideChoiceDialog(simpledialog.Dialog):
    """Elección explícita de un lado, sin la semántica Sí/No de GTK."""
    def __init__(self, parent, title: str, question: str):
        self.question = question
        self.result: str | None = None
        super().__init__(parent, title)

    def body(self, master):
        ttk.Label(master, text=self.question, wraplength=320).pack(padx=20, pady=(16, 10))

    def buttonbox(self):
        box = ttk.Frame(self)
        ttk.Button(box, text="Izquierda", command=lambda: self.choose("left")).pack(side="left", padx=5)
        ttk.Button(box, text="Derecha", command=lambda: self.choose("right")).pack(side="left", padx=5)
        ttk.Button(box, text="Cancelar", command=self.cancel).pack(side="left", padx=5)
        box.pack(pady=(0, 14))
        self.bind("<Escape>", self.cancel)

    def choose(self, side: str):
        self.result = side
        self.ok()


class RoundedButton(tk.Canvas):
    """Botón de lienzo con esquinas redondeadas y respuesta visual."""
    def __init__(self, parent, text: str, command, width: int = 98, height: int = 38):
        super().__init__(parent, width=width, height=height, background="#f5f1e8",
                         highlightthickness=0, borderwidth=0, cursor="hand2",
                         takefocus=True)
        self.label = text
        self.command = command
        self.button_width = width
        self.button_height = height
        self.state_name = "normal"
        self.bind("<Enter>", lambda _event: self._set_state("hover"))
        self.bind("<Leave>", lambda _event: self._set_state("normal"))
        self.bind("<ButtonPress-1>", lambda _event: self._set_state("pressed"))
        self.bind("<ButtonRelease-1>", self._release)
        self.bind("<space>", self._keyboard_activate)
        self.bind("<Return>", self._keyboard_activate)
        self.bind("<FocusIn>", lambda _event: self._draw())
        self.bind("<FocusOut>", lambda _event: self._draw())
        self._draw()

    def _rounded_polygon(self, x1, y1, x2, y2, radius, **options):
        points = [x1 + radius, y1, x2 - radius, y1, x2, y1, x2, y1 + radius,
                  x2, y2 - radius, x2, y2, x2 - radius, y2, x1 + radius, y2,
                  x1, y2, x1, y2 - radius, x1, y1 + radius, x1, y1]
        return self.create_polygon(points, smooth=True, splinesteps=24, **options)

    def _draw(self):
        self.delete("all")
        colors = {"normal": "#294766", "hover": "#355d84", "pressed": "#1d344d"}
        self._rounded_polygon(3, 4, self.button_width - 1, self.button_height - 1,
                              9, fill="#d8d1c5", outline="")
        outline = "#86a9ca" if self.focus_get() == self else colors[self.state_name]
        self._rounded_polygon(1, 1, self.button_width - 3, self.button_height - 4,
                              9, fill=colors[self.state_name], outline=outline, width=2)
        self.create_text(self.button_width / 2 - 1, self.button_height / 2 - 2,
                         text=self.label, fill="#ffffff", font=("DejaVu Sans", 12))

    def _set_state(self, state: str):
        self.state_name = state
        self._draw()

    def _release(self, event):
        inside = 0 <= event.x <= self.button_width and 0 <= event.y <= self.button_height
        self._set_state("hover" if inside else "normal")
        if inside:
            self.focus_set()
            self.command()

    def _keyboard_activate(self, _event):
        self.command()
        return "break"


class LogicTutorApp(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title("Tutor de lógica proposicional")
        self.geometry("1050x680")
        self.minsize(840, 520)
        self.state_model: ProofState | None = None
        self.current_file: Path | None = None
        self.show_derived_rules = tk.BooleanVar(value=True)
        self.undo_stack: list[dict] = []
        self.redo_stack: list[dict] = []
        self._highlight_job: str | None = None
        self._build_menu()
        self._build_ui()

    def _build_menu(self):
        menu = tk.Menu(self)
        file_menu = tk.Menu(menu, tearoff=False)
        file_menu.add_command(label="Nuevo", accelerator="Ctrl+N", command=self.new_exercise)
        file_menu.add_command(label="Abrir", accelerator="Ctrl+O", command=self.open_file)
        file_menu.add_separator()
        file_menu.add_command(label="Guardar", accelerator="Ctrl+S", command=self.save_file)
        file_menu.add_command(label="Guardar como...", command=lambda: self.save_file(True))
        file_menu.add_separator()
        file_menu.add_command(label="Salir", command=self.destroy)
        menu.add_cascade(label="Archivo", menu=file_menu)
        edit_menu = tk.Menu(menu, tearoff=False)
        edit_menu.add_command(label="Deshacer", accelerator="Ctrl+Z", command=self.undo)
        edit_menu.add_command(label="Rehacer", accelerator="Ctrl+Y", command=self.redo)
        menu.add_cascade(label="Editar", menu=edit_menu)
        options_menu = tk.Menu(menu, tearoff=False)
        options_menu.add_checkbutton(label="Usar reglas derivadas", variable=self.show_derived_rules,
                                     command=self.toggle_derived_rules)
        menu.add_cascade(label="Opciones", menu=options_menu)
        generic_menu = tk.Menu(menu, tearoff=False)
        # Información sobre el programa
        generic_menu.add_command(label="Acerca de", command=self.show_information)
        menu.add_cascade(label="Información", menu=generic_menu)
        self.config(menu=menu)
        self.bind_all("<Control-n>", lambda _e: self.new_exercise())
        self.bind_all("<Control-o>", lambda _e: self.open_file())
        self.bind_all("<Control-s>", lambda _e: self.save_file())
        self.bind_all("<Control-z>", lambda _e: self.undo())
        self.bind_all("<Control-y>", lambda _e: self.redo())

    def _build_ui(self):
        # Los estilos ttk del sistema pueden escoger una fuente de iconos para
        # caracteres como ∧, ∨ o →. Fijamos la misma familia Unicode que ya se
        # usa correctamente en el encabezado, pero solo en reglas y tabla.
        style = ttk.Style(self)
        if "clam" in style.theme_names():
            style.theme_use("clam")
        warm = "#f5f1e8"
        navy = "#243b5a"
        self.configure(background=warm)
        style.configure("App.TFrame", background=warm)
        style.configure("Card.TFrame", background="#ffffff", relief="solid", borderwidth=1)
        style.configure("CardTitle.TLabel", background="#ffffff", foreground="#687386",
                        font=("DejaVu Sans", 10, "bold"))
        style.configure("CardText.TLabel", background="#ffffff")
        style.configure("Logic.Treeview", font=("DejaVu Sans", 13), rowheight=31, indent=0,
                        background="#ffffff", fieldbackground="#ffffff", foreground="#202735")
        style.configure("Logic.Treeview.Heading", font=("DejaVu Sans", 11, "bold"))
        style.map("Logic.Treeview", background=[("selected", navy)],
                  foreground=[("selected", "#ffffff")])
        style.configure("Logic.TButton", font=("DejaVu Sans", 12),
                        foreground="#ffffff", background=navy)
        style.map("Logic.TButton", background=[("active", "#315278"), ("pressed", "#1b2d45")])
        style.configure("Rules.TLabelframe", background=warm)
        style.configure("Rules.TLabelframe.Label", background=warm, foreground=navy)

        outer = ttk.Frame(self, padding=14, style="App.TFrame")
        outer.pack(fill="both", expand=True)
        statement = ttk.Frame(outer, style="App.TFrame")
        statement.pack(fill="x", pady=(0, 14))
        premises_card = ttk.Frame(statement, padding=12, style="Card.TFrame")
        premises_card.pack(side="left", fill="both", expand=True, padx=(0, 7))
        ttk.Label(premises_card, text="PREMISAS", style="CardTitle.TLabel").pack(anchor="w")
        self.premise_label = ttk.Label(premises_card, text="Archivo > Nuevo para comenzar",
                                       font=("DejaVu Sans", 13), justify="left", style="CardText.TLabel")
        self.premise_label.pack(anchor="w", pady=(5, 0))
        objective_card = ttk.Frame(statement, padding=12, style="Card.TFrame")
        objective_card.pack(side="right", fill="both", expand=True, padx=(7, 0))
        ttk.Label(objective_card, text="OBJETIVO", style="CardTitle.TLabel").pack(anchor="w")
        objective_line = ttk.Frame(objective_card, style="Card.TFrame")
        objective_line.pack(fill="x", pady=(5, 0))
        self.conclusion_label = ttk.Label(objective_line, text="", font=("DejaVu Sans", 13, "bold"),
                                          style="CardText.TLabel")
        self.conclusion_label.pack(side="left")
        self.status_label = ttk.Label(objective_card, text="", font=("DejaVu Sans", 10, "bold"),
                                      style="CardText.TLabel")
        self.status_label.pack(anchor="w", pady=(7, 0))

        content = ttk.Frame(outer, style="App.TFrame")
        content.pack(fill="both", expand=True)
        columns = ("number", "reason", "refs")
        self.tree = ttk.Treeview(content, columns=columns, show="tree headings",
                                 selectmode="extended", style="Logic.Treeview")
        self.tree.heading("#0", text="Demostración")
        self.tree.heading("number", text="N.º")
        self.tree.heading("reason", text="Regla")
        self.tree.heading("refs", text="Líneas")
        self.tree.column("#0", width=520)
        self.tree.column("number", width=55, stretch=False, anchor="e")
        self.tree.column("reason", width=85, stretch=False, anchor="center")
        self.tree.column("refs", width=85, stretch=False, anchor="center")
        self.tree.tag_configure("premise", background="#eceff2", foreground="#3f4854")
        self.tree.tag_configure("hypothesis", background="#fff6cf", foreground="#303541")
        self.tree.tag_configure("closed", background="#f2f1ed", foreground="#8a8d91")
        self.tree.tag_configure("derived", background="#ffffff", foreground="#202735")
        self.tree.tag_configure("recent", background="#dbe9f7", foreground="#162b44")
        self.tree.bind("<Double-1>", self.show_line_details)
        scroll = ttk.Scrollbar(content, orient="vertical", command=self.tree.yview)
        self.tree.configure(yscrollcommand=scroll.set)
        self.tree.pack(side="left", fill="both", expand=True)
        scroll.pack(side="left", fill="y")

        self.rules_panel = ttk.Frame(content, style="App.TFrame")
        self.rules_panel.pack(side="right", fill="y", padx=(12, 0))
        elementary = ttk.LabelFrame(self.rules_panel, text="Reglas elementales", padding=9,
                                    style="Rules.TLabelframe")
        elementary.pack(fill="x")
        elementary_buttons = [
            ("I∧", self.do_iand), ("E∧", self.do_eand),
            ("I→", self.do_iimp), ("E→", self.do_eimp),
            ("I∨", self.do_ior), ("E∨", self.do_eor),
            ("I¬", self.do_inot), ("E¬", self.do_enot),
            ("H", self.do_hypothesis), ("Contr. (⊥)", self.do_contradiction),
        ]
        self._place_rule_buttons(elementary, elementary_buttons)

        self.derived_frame = ttk.LabelFrame(self.rules_panel, text="Reglas derivadas", padding=9,
                                            style="Rules.TLabelframe")
        self.derived_frame.pack(fill="x", pady=(14, 0))
        derived_buttons = [
            ("MT", self.do_mt), ("SD", self.do_sd),
            ("Ctrp", self.do_ctrp), ("Dup", self.do_dup),
            ("SH", self.do_sh), ("DC", self.do_dc),
            ("DM", self.do_dm), ("Exp", self.do_exp),
        ]
        self._place_rule_buttons(self.derived_frame, derived_buttons)
        ttk.Label(self.rules_panel, text="Selecciona primero las líneas necesarias.",
                  justify="center", background="#f5f1e8").pack(pady=(12, 0))

    def _place_rule_buttons(self, parent, buttons):
        for index, (label, command) in enumerate(buttons):
            row, column = divmod(index, 2)
            RoundedButton(parent, text=label, command=command).grid(
                row=row, column=column, padx=4, pady=3, sticky="ew")
        parent.columnconfigure(0, weight=1)
        parent.columnconfigure(1, weight=1)

    def show_information(self):
        window = tk.Toplevel(self)
        window.title("Datos")
        window.geometry("460x260")
        window.minsize(340, 190)
        window.configure(background="#f5f1e8")
        card = tk.Frame(window, background="#ffffff", highlightbackground="#d8d1c5",
                        highlightthickness=1, padx=22, pady=20)
        card.pack(fill="both", expand=True, padx=18, pady=18)
        tk.Label(card, text="Información", anchor="w", background="#ffffff",
                 foreground="#243b5a", font=("DejaVu Sans", 14, "bold")).pack(fill="x")
        tk.Label(card, text="(c) 2026, Nino Guallart.\n\n"
                            "Libre de difusión para uso educativo.",
                 anchor="nw", justify="left", wraplength=380, background="#ffffff",
                 foreground="#3f4854", font=("DejaVu Sans", 11)).pack(fill="both", expand=True,
                                                                       pady=(16, 0))
        window.transient(self)
        window.grab_set()

    def toggle_derived_rules(self):
        if not hasattr(self, "derived_frame"):
            return
        if self.show_derived_rules.get():
            self.derived_frame.pack(fill="x", pady=(14, 0), before=self.rules_panel.winfo_children()[-1])
        else:
            self.derived_frame.pack_forget()

    def require_state(self) -> ProofState:
        if self.state_model is None:
            raise RuleError("Crea o abre un ejercicio primero.")
        return self.state_model

    def selected(self, count: int) -> list[int]:
        values = sorted(int(item) for item in self.tree.selection())
        if len(values) != count:
            raise RuleError(f"Selecciona exactamente {count} línea(s).")
        state = self.require_state()
        for number in values:
            state.get(number)
        return values

    def apply(self, operation):
        try:
            state = self.require_state()
            before = state.to_dict()
            old_count = len(state.lines)
            operation()
            after = state.to_dict()
            if after != before:
                self.undo_stack.append(before)
                self.redo_stack.clear()
            new_line = len(state.lines) if len(state.lines) > old_count else None
            self.refresh(new_line)
        except (RuleError, FormulaError) as exc:
            messagebox.showwarning("No se puede aplicar la regla", str(exc), parent=self)

    def ask_formula(self, prompt: str) -> Formula | None:
        text = simpledialog.askstring("Nueva fórmula", prompt, parent=self)
        if text is None:
            return None
        return parse_formula(text)

    def new_exercise(self):
        dialog = NewExerciseDialog(self, "Nuevo ejercicio")
        if dialog.result:
            premises, conclusion = dialog.result
            self.state_model = ProofState(premises, conclusion)
            self.current_file = None
            self.undo_stack.clear()
            self.redo_stack.clear()
            self.refresh()

    def _line_tag(self, line: ProofLine, active_scopes: set[int]) -> str:
        if line.reason == "Premisa":
            return "premise"
        if any(scope not in active_scopes for scope in line.scope):
            return "closed"
        if line.hypothesis:
            return "hypothesis"
        return "derived"

    def refresh(self, new_line: int | None = None):
        state = self.require_state()
        for item in self.tree.get_children():
            self.tree.delete(item)
        scope_parents: dict[int, str] = {}
        scope_openings: dict[int, int] = {}
        opening_scopes: dict[int, int] = {}
        scope_endings: dict[int, int] = {}
        for line in state.lines:
            if line.hypothesis and line.scope:
                scope_id = line.scope[-1]
                scope_openings[scope_id] = line.number
                opening_scopes[line.number] = scope_id
        for line in state.lines:
            if line.reason in {"I→", "I¬"} and len(line.refs) == 2:
                scope_id = opening_scopes.get(line.refs[0])
                if scope_id is not None:
                    scope_endings[scope_id] = line.refs[1]
        active_scopes = set(state.scope)
        for line in state.lines:
            if line.hypothesis:
                outer_scope = line.scope[:-1]
                parent = scope_parents.get(outer_scope[-1], "") if outer_scope else ""
            else:
                parent = scope_parents.get(line.scope[-1], "") if line.scope else ""
            guides = []
            for scope_id in line.scope:
                if line.number == scope_openings.get(scope_id):
                    guides.append("┌─ ")
                elif line.number == scope_endings.get(scope_id):
                    guides.append("└─ ")
                else:
                    guides.append("│  ")
            formula = "".join(guides) + line.formula.pretty()
            refs = ", ".join(map(str, line.refs))
            tag = "recent" if line.number == new_line else self._line_tag(line, active_scopes)
            self.tree.insert(parent, "end", iid=str(line.number), text=formula,
                             values=(line.number, line.reason, refs), tags=(tag,), open=True)
            if line.hypothesis and line.scope:
                scope_parents[line.scope[-1]] = str(line.number)
        if new_line:
            self.after_idle(lambda: self._center_and_highlight(new_line))
        premise_text = "\n".join("— " + p.pretty() for p in state.premises) or "(Sin premisas)"
        self.premise_label.config(text=premise_text)
        self.conclusion_label.config(text="∴  " + state.conclusion.pretty())
        if state.solved():
            self.status_label.config(text="✓  Demostración completada", foreground="#16833b")
        else:
            self.status_label.config(text="", foreground="")

    def _center_and_highlight(self, number: int):
        item = str(number)
        if not self.tree.exists(item):
            return
        self.tree.see(item)
        total = max(1, len(self.require_state().lines))
        visible = max(1, self.tree.winfo_height() // 31)
        self.tree.yview_moveto(max(0.0, min(1.0, (number - visible / 2) / total)))
        if self._highlight_job:
            self.after_cancel(self._highlight_job)
        self._highlight_job = self.after(2200, lambda: self._clear_highlight(number))

    def _clear_highlight(self, number: int):
        item = str(number)
        if self.state_model and self.tree.exists(item) and number <= len(self.state_model.lines):
            line = self.state_model.lines[number - 1]
            self.tree.item(item, tags=(self._line_tag(line, set(self.state_model.scope)),))
        self._highlight_job = None

    def undo(self):
        if not self.state_model or not self.undo_stack:
            return
        self.redo_stack.append(self.state_model.to_dict())
        self.state_model = ProofState.from_dict(self.undo_stack.pop())
        self.refresh()

    def redo(self):
        if not self.state_model or not self.redo_stack:
            return
        self.undo_stack.append(self.state_model.to_dict())
        self.state_model = ProofState.from_dict(self.redo_stack.pop())
        self.refresh()

    def show_line_details(self, event):
        item = self.tree.identify_row(event.y)
        if not item or not self.state_model:
            return
        self.tree.selection_set(item)
        line = self.state_model.get(int(item), accessible=False)
        refs = ", ".join(map(str, line.refs)) or "ninguna"
        popup = tk.Toplevel(self)
        popup.overrideredirect(True)
        popup.configure(background="#243b5a")
        text = f"Línea {line.number}: {line.formula.pretty()}\nRegla: {line.reason} · Referencias: {refs}"
        tk.Label(popup, text=text, justify="left", padx=12, pady=8,
                 font=("DejaVu Sans", 10), background="#243b5a", foreground="white").pack()
        popup.geometry(f"+{event.x_root + 12}+{event.y_root + 12}")
        popup.after(2800, popup.destroy)

    def do_iand(self):
        self.apply(lambda: self.require_state().introduce_and(*self.selected(2)))

    def do_eand(self):
        def op():
            number = self.selected(1)[0]
            dialog = SideChoiceDialog(self, "Eliminar conjunción", "¿Qué fórmula quieres extraer?")
            if dialog.result is None:
                return
            self.require_state().eliminate_and(number, dialog.result)
        self.apply(op)

    def do_eimp(self):
        self.apply(lambda: self.require_state().eliminate_imp(*self.selected(2)))

    def do_hypothesis(self):
        def op():
            formula = self.ask_formula("Fórmula que se supondrá como hipótesis:")
            if formula:
                self.require_state().open_hypothesis(formula)
        self.apply(op)

    def do_iimp(self):
        self.apply(lambda: self.require_state().introduce_imp(self.selected(1)[0]))

    def do_contradiction(self):
        self.apply(lambda: self.require_state().contradiction(*self.selected(2)))

    def do_inot(self):
        self.apply(lambda: self.require_state().introduce_not(self.selected(1)[0]))

    def do_enot(self):
        self.apply(lambda: self.require_state().eliminate_not(self.selected(1)[0]))

    def do_ior(self):
        def op():
            number = self.selected(1)[0]
            dialog = SideChoiceDialog(self, "Introducir disyunción", "¿En qué lado quieres añadir la nueva fórmula?")
            if dialog.result is None:
                return
            formula = self.ask_formula("Nueva fórmula para la disyunción:")
            if formula:
                self.require_state().introduce_or(number, formula, dialog.result)
        self.apply(op)

    def do_eor(self):
        def op():
            selected = self.selected(3)
            state = self.require_state()
            # Se prueba cada línea como disyunción. Así la regla no depende del
            # orden de selección ni de una clasificación previa de la interfaz.
            errors = []
            for disjunction in selected:
                implications = [n for n in selected if n != disjunction]
                try:
                    state.eliminate_or(disjunction, *implications)
                    return
                except RuleError as exc:
                    errors.append(str(exc))
            raise RuleError("E∨ requiere una disyunción y dos implicaciones que concluyan la misma fórmula.")
        self.apply(op)

    def do_mt(self):
        self.apply(lambda: self.require_state().modus_tollens(*self.selected(2)))

    def do_sd(self):
        self.apply(lambda: self.require_state().disjunctive_syllogism(*self.selected(2)))

    def do_ctrp(self):
        self.apply(lambda: self.require_state().contraposition(self.selected(1)[0]))

    def do_dup(self):
        self.apply(lambda: self.require_state().duplication(self.selected(1)[0]))

    def do_sh(self):
        self.apply(lambda: self.require_state().hypothetical_syllogism(*self.selected(2)))

    def do_dc(self):
        def op():
            selected = self.selected(3)
            state = self.require_state()
            for disjunction in selected:
                implications = [n for n in selected if n != disjunction]
                try:
                    state.constructive_dilemma(disjunction, *implications)
                    return
                except RuleError:
                    continue
            raise RuleError("DC requiere A ∨ B, A → C y B → D.")
        self.apply(op)

    def do_dm(self):
        self.apply(lambda: self.require_state().de_morgan(self.selected(1)[0]))

    def do_exp(self):
        self.apply(lambda: self.require_state().export_import(self.selected(1)[0]))

    def save_file(self, save_as: bool = False):
        try:
            state = self.require_state()
        except RuleError as exc:
            messagebox.showwarning("Guardar", str(exc), parent=self)
            return
        path = self.current_file
        if save_as or path is None:
            chosen = filedialog.asksaveasfilename(parent=self, defaultextension=".ldp",
                                                  filetypes=[("Demostración lógica", "*.ldp"), ("JSON", "*.json")])
            if not chosen:
                return
            path = Path(chosen)
        path.write_text(json.dumps(state.to_dict(), ensure_ascii=False, indent=2), encoding="utf-8")
        self.current_file = path
        self.title(f"Tutor de lógica proposicional — {path.name}")

    def open_file(self):
        chosen = filedialog.askopenfilename(parent=self,
                                            filetypes=[("Demostración lógica", "*.ldp"), ("JSON", "*.json"), ("Todos", "*")])
        if not chosen:
            return
        try:
            data = json.loads(Path(chosen).read_text(encoding="utf-8"))
            self.state_model = ProofState.from_dict(data)
            self.current_file = Path(chosen)
            self.undo_stack.clear()
            self.redo_stack.clear()
            self.title(f"Tutor de lógica proposicional — {self.current_file.name}")
            self.refresh()
        except (OSError, KeyError, ValueError, json.JSONDecodeError) as exc:
            messagebox.showerror("No se pudo abrir", str(exc), parent=self)

def main():
    app = LogicTutorApp()
    app.mainloop()


if __name__ == "__main__":
    main()
