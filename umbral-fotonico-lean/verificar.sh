#!/bin/sh
set -eu
set -f
cd "$(dirname "$0")"
case "${1-}" in
  ''|--articulo) ;;
  *) printf '%s\n' 'Uso: ./verificar.sh [--articulo]' >&2; exit 2 ;;
esac

local_elan="$HOME/.cache/umbral-fotonico-lean/elan"
if [ -x "$local_elan/bin/lake" ]; then
  export ELAN_HOME="$local_elan"
  export PATH="$ELAN_HOME/bin:$PATH"
elif ! command -v lake >/dev/null 2>&1 && [ -x "$HOME/.elan/bin/lake" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi
if ! command -v lake >/dev/null 2>&1; then
  printf '%s\n' 'Este proyecto requiere Lean con Elan y Lake. Instalación oficial en https://lean-lang.org/install/' >&2
  exit 1
fi

# Lake usa lean-toolchain y las revisiones fijadas en lake-manifest.json.
modules=$(awk '/^import Mathlib\.[[:alnum:].]+$/ { print $2 }' Umbral.lean)
need_cache=no
for module in $modules; do
  module_path=$(printf '%s' "$module" | tr . /)
  if [ ! -f ".lake/packages/mathlib/.lake/build/lib/lean/$module_path.olean" ]; then
    need_cache=yes
    break
  fi
done
if [ "$need_cache" = yes ]; then
  MATHLIB_NO_CACHE_ON_UPDATE=1 lake exe cache get $modules
fi

lake env lean --version
lake env lean -DwarningAsError=true Umbral.lean
printf '%s\n' 'Verificación correcta para h = 1.'
if [ "${1-}" = --articulo ]; then
  lake build Umbral
  lake env lean -DwarningAsError=true Extensiones.lean
  python3 manuscrito/verificacion_exacta.py
  printf '%s\n' 'Verificación del suplemento completada.'
fi
